import RamanujanTau.BLMT.Chain

/-!
# BLMT Lemma 2.1: `L_r(b)` in terms of `r`-colored partitions

`p_r(n)` is defined by `Σ p_r(n) qⁿ = 1/(q;q)_∞^r` (`p_r(n) = 0` for `n < 0`). With
`e_k = (ℓ^{2k} − 1)/24` (`BoylanWebb.ek`) and `e_b = e_{⌈b/2⌉}` (`BoylanWebb.eB`):

  `L_r(b) = (q;q)_∞^r · Σ_m p_r(ℓ^b m − r e_b) qᵐ`          (`b` even),
  `L_r(b) = (q^ℓ;q^ℓ)_∞^r · Σ_m p_r(ℓ^b m − r e_b) qᵐ`      (`b` odd).

In `q^{1/24}` notation this is BLMT's `L_r(b) = η^r(ℓz) Σ p_r((ℓ^b n + r)/24) q^{n/24}` (`b` odd). The
unit prefactor drops out of every linear relation mod `ℓ` (`Ψ_rel_iff`).
-/

set_option autoImplicit false

namespace BLMT
open PowerSeries BoylanWebb MockTheta5.JTP
open RankProof (Ea)

/-- `p_r(n)`, `n ∈ ℤ`: the `r`-colored partition numbers, `Σ p_r(n) qⁿ = (q;q)_∞^{−r}`. -/
noncomputable def prZ (r : ℕ) (n : ℤ) : ℤ := if n < 0 then 0 else coeff n.toNat (partitionGF ^ r)

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- `P_r(b) = Σ_m p_r(ℓ^b m − r e_b) qᵐ`. -/
noncomputable def Prser (r b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => prZ r ((ℓ : ℤ) ^ b * m - r * eB ℓ b)

lemma prZ_neg (r : ℕ) {n : ℤ} (h : n < 0) : prZ r n = 0 := by rw [prZ, if_pos h]

/-- **BLMT Lemma 2.1.** -/
theorem Lr_eq_partition (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r b : ℕ) :
    Lr ℓ r (2 * b) = qfacInf ^ r * Prser ℓ r (2 * b) ∧
      Lr ℓ r (2 * b + 1) = Ea ℓ (hℓ0 ℓ) (qfacInf ^ r) * Prser ℓ r (2 * b + 1) := by
  have heB0 : ∀ k, eB ℓ (2 * k) = ek ℓ k := fun k => by rw [eB]; congr 1; omega
  have heB1 : ∀ k, eB ℓ (2 * k + 1) = ek ℓ (k + 1) := fun k => by rw [eB]; congr 1; omega
  have hpq : qfacInf ^ r * partitionGF ^ r = 1 := by rw [← mul_pow, qfac_mul_pgf, one_pow]
  have hodd : ∀ k, Lr ℓ r (2 * k) = qfacInf ^ r * Prser ℓ r (2 * k) →
      Lr ℓ r (2 * k + 1) = Ea ℓ (hℓ0 ℓ) (qfacInf ^ r) * Prser ℓ r (2 * k + 1) := by
    intro k hk
    rw [Lr_succ_odd ℓ r _ (not_even_2b1 k), Dr, hk, Φ, mul_pow, mul_pow, ← pow_mul, ← map_pow,
      Ea_sq,
      show X ^ (δ ℓ * r) * Ea ℓ (hℓ0 ℓ) (Ea ℓ (hℓ0 ℓ) (qfacInf ^ r)) * partitionGF ^ r *
          (qfacInf ^ r * Prser ℓ r (2 * k)) =
        Ea ℓ (hℓ0 ℓ) (Ea ℓ (hℓ0 ℓ) (qfacInf ^ r)) * (X ^ (δ ℓ * r) * Prser ℓ r (2 * k)) *
          (qfacInf ^ r * partitionGF ^ r) by ring,
      hpq, mul_one, U_Ea_mul]
    congr 1
    ext m
    rw [coeff_U, coeff_X_pow_mul', Prser, Prser, coeff_mk, heB1, ek_succ ℓ h24]
    split_ifs with hm
    · rw [coeff_mk, heB0, Nat.cast_sub hm]; push_cast; congr 1; ring
    · rw [coeff_mk, prZ_neg]
      have h1 : (ℓ : ℤ) * m < δ ℓ * r := by exact_mod_cast (not_le.mp hm)
      have h2 : (0 : ℤ) < (ℓ : ℤ) ^ (2 * k) := pow_pos (by exact_mod_cast (Nat.pos_of_ne_zero (hℓ0 ℓ))) _
      have h3 := ek_nonneg ℓ k
      have hr : (0 : ℤ) ≤ r := by positivity
      have : (ℓ : ℤ) ^ (2 * k + 1) * m = (ℓ : ℤ) ^ (2 * k) * (ℓ * m) := by ring
      rw [this]
      nlinarith [mul_nonneg hr h3, mul_lt_mul_of_pos_left h1 h2]
  induction b with
  | zero =>
    have h0 : Lr ℓ r (2 * 0) = qfacInf ^ r * Prser ℓ r (2 * 0) := by
      rw [show Lr ℓ r (2 * 0) = 1 from rfl, ← hpq]
      congr 1
      ext m
      rw [Prser, coeff_mk, heB0, ek, prZ]
      simp
    exact ⟨h0, hodd 0 h0⟩
  | succ b ih =>
    have h0 : Lr ℓ r (2 * (b + 1)) = qfacInf ^ r * Prser ℓ r (2 * (b + 1)) := by
      rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring, Lr_succ_even ℓ r _ ⟨b + 1, by ring⟩, ih.2,
        U_Ea_mul]
      congr 1
      ext m
      rw [coeff_U, Prser, Prser, coeff_mk, coeff_mk, heB1,
        show 2 * b + 1 + 1 = 2 * (b + 1) by ring, heB0]
      push_cast; congr 1; ring
    exact ⟨h0, hodd (b + 1) h0⟩

/-- For odd `b`, `L_r(b) mod ℓ = (unit)·P_r(b) mod ℓ`, so linear relations between odd `L_r`'s are
exactly linear relations between the partition series `P_r`. -/
lemma Ψ_rel_iff (h24 : 24 * δ ℓ + 1 = ℓ ^ 2) (r j₁ j₂ : ℕ) (a : ZMod ℓ) :
    Ψ ℓ (Lr ℓ r (2 * j₁ + 1)) = C a * Ψ ℓ (Lr ℓ r (2 * j₂ + 1)) ↔
      ∀ m : ℕ, ((prZ r ((ℓ : ℤ) ^ (2 * j₁ + 1) * m - r * eB ℓ (2 * j₁ + 1)) : ℤ) : ZMod ℓ) =
        a * ((prZ r ((ℓ : ℤ) ^ (2 * j₂ + 1) * m - r * eB ℓ (2 * j₂ + 1)) : ℤ) : ZMod ℓ) := by
  have hE : IsUnit (Ψ ℓ (Ea ℓ (hℓ0 ℓ) (qfacInf ^ r))) :=
    ((isUnit_qfacInf.pow r).map (Ea ℓ (hℓ0 ℓ))).map (Ψ ℓ)
  rw [(Lr_eq_partition ℓ h24 r j₁).2, (Lr_eq_partition ℓ h24 r j₂).2, map_mul, map_mul,
    mul_left_comm, hE.mul_right_inj]
  constructor
  · intro h m
    have := congrArg (coeff m) h
    rwa [coeff_C_mul, coeff_map, coeff_map, Prser, Prser, coeff_mk, coeff_mk] at this
  · intro h
    ext m
    rw [coeff_C_mul, coeff_map, coeff_map, Prser, Prser, coeff_mk, coeff_mk]
    exact h m

end BLMT
