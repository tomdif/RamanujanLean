/-
# Bridge: Axiom's Ramanujan–Petersson theorem ⇒ `DeligneBound`

AxiomMath/RamanujanPetersson (public 2026-11-29) proves, with standard axioms only,
`RamanujanPeterssonGeneral.ramanujan_petersson` (statement in its Mathlib-only
`Challenge/Basic.lean`). Their repo needs Stacks + a newer toolchain, so we cannot import it
here. Instead we restate their theorem verbatim as the Prop `AxiomRPStatement` and prove

  `deligneBound_of_axiomRP : AxiomRPStatement → DeligneBound`

by instantiating it at `N = 1`, `k = 12`, `f = Δ`. The only inputs are
`qExpansion_discriminant_coeff` (coeffs of Δ are τ) and `tau_master` (Hecke relation).
-/
import RamanujanTau.TauHeckeBound
import RamanujanTau.HeckeQExp
import RamanujanTau.Deligne
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import RamanujanTau.VoronoiPointwise.DeligneTau

open ModularForm UpperHalfPlane CongruenceSubgroup Finset
open scoped MatrixGroups

namespace RamanujanTau.AxiomRP

/-- Verbatim from Axiom's `Challenge/Basic.lean`. -/
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- Verbatim from Axiom's `Challenge/Basic.lean`. -/
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n

/-- The statement of Axiom's `RamanujanPeterssonGeneral.ramanujan_petersson`. -/
def AxiomRPStatement : Prop :=
  ∀ (N : ℕ) [NeZero N] (k : ℤ) (_hk : 2 ≤ k)
    (f : CuspForm (Gamma0 N) k) (_h₁ : coeff f 1 = 1)
    (_heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt f p c),
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2)

lemma gamma0_one_eq : ((Gamma0 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  have : Gamma0 1 = ⊤ := by
    ext A; simp [Gamma0_mem, Subsingleton.elim ((A 1 0 : ℤ) : ZMod 1) 0]
  rw [this, ← MonoidHom.range_eq_map]

/-- Δ as a cusp form on `Γ₀(1)`. -/
noncomputable def Δ0 : CuspForm (Gamma0 1) 12 :=
  CuspForm.mcast rfl CuspForm.discriminant gamma0_one_eq

lemma coeff_Δ0 (n : ℕ) : coeff Δ0 n = ((τ n : ℤ) : ℂ) := by
  show (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff n = _
  rw [tau_eq_tauPS, ← DiscriminantBridge.qExpansion_discriminant_coeff]; rfl

lemma tau_zero' : τ 0 = 0 := by
  have h := coeff_Δ0 0
  rw [show coeff Δ0 0 = (qExpansion 1 DiscriminantBridge.Δmod).coeff 0 from rfl,
    DiscriminantBridge.coeff_zero_discriminant] at h
  exact_mod_cast h.symm

lemma Δ0_eigen (p : ℕ) (hp : p.Prime) : IsHeckeEigenformAt Δ0 p (τ p : ℂ) := by
  intro n
  simp only [coeff_Δ0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tau_zero']
  have h := tau_master hp (n := n) hn
  have h' : ((τ p * τ n : ℤ) : ℂ) =
      ((τ (p * n) + (if p ∣ n then (p : ℤ) ^ 11 * τ (n / p) else 0) : ℤ) : ℂ) := by rw [h]
  push_cast at h'
  rw [h']
  split_ifs
  · simp; left; norm_num [← zpow_natCast]
  · simp

/-- **Axiom's Ramanujan–Petersson theorem implies our `DeligneBound`.** -/
theorem deligneBound_of_axiomRP (hRP : AxiomRPStatement) : DeligneBound := by
  refine ⟨fun p hp => ?_⟩
  have h1 : coeff Δ0 1 = 1 := by rw [coeff_Δ0, tau_one]; simp
  have hb := hRP 1 12 (by norm_num) Δ0 h1
    (fun q hq _ => ⟨_, Δ0_eigen q hq⟩) p hp (by simpa using hp.one_lt.ne')
  rw [coeff_Δ0, Complex.norm_intCast] at hb
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsq : ((p : ℝ) ^ ((((12 : ℤ) : ℝ) - 1) / 2)) ^ 2 = (p : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
  have : ((τ p : ℝ)) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, hsq] at this; linarith
  exact_mod_cast this

/-- Sample downstream use: given Axiom's theorem, `|τ(n)| ≤ d(n) n^{11/2}` for every `n`.
Every other `[DeligneBound]` result in the repo is discharged the same way. -/
theorem abs_tau_le_divisors_of_axiomRP (hRP : AxiomRPStatement) (n : ℕ) :
    |((τ n : ℤ) : ℝ)| ≤ (#n.divisors : ℝ) * (n : ℝ) ^ (11 / 2 : ℝ) := by
  haveI := deligneBound_of_axiomRP hRP
  exact VoronoiPointwise.abs_tau_le_divisors n

end RamanujanTau.AxiomRP
