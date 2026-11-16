import RamanujanTau.BLMT.Cert2_19
import RamanujanTau.BLMT.Cert4_17
import RamanujanTau.BLMT.Partition
import RamanujanTau.BLBound.Modules

/-!
# Counterexamples to the BLMT conjecture `d_ℓ(r) = 0` for `ℓ ≥ r + 5`

Belmont–Lee–Musat–Trebat-Leder (arXiv 1510.01202) Thm 1.1 gives `b_ℓ(r,1) ≤ 2 d_ℓ(r) + 1`; they
conjecture `d_ℓ(r) = 0` for `ℓ ≥ r + 5`. For `(r, ℓ) = (2, 19)` and `(4, 17)` the odd chain does *not*
stabilize at `b = 1`:

* `L_r(1) mod ℓ ∉ Λ^odd(r,3,1)`;
* `X = D_r ∘ U : Λ^odd(r,1,1) → Λ^odd(r,3,1)` is not a bijection;
* `Λ^odd(r,3,1)` is the line through `L_r(3)`: `L_r(2k+3) ≡ c^k L_r(3)` (`c = 14` resp. `13`).

So `b_ℓ(r,1) ≥ 3`, forcing `d_ℓ(r) ≥ 1`. The statements are also given in the conventions of
`RamanujanTau.BLBound` (`redm ℓ 1`, coefficients in `ZMod (ℓ^1)`) and for the colored partition
numbers `p_r(n)` (BLMT Lemma 2.1, `Lr_eq_partition`).
-/

set_option autoImplicit false

namespace BLMT
open PowerSeries BoylanWebb RamanujanTau.BLBound

/-- `Λ^odd(r,b,m)` in the `BLBound.Modules` conventions (coefficients mod `ℓ^m`). -/
noncomputable def LamOddm (ℓ : ℕ) [Fact ℓ.Prime] (r m b : ℕ) :
    Submodule (Rm ℓ m) (PowerSeries (Rm ℓ m)) :=
  Submodule.span (Rm ℓ m) {g | ∃ β : ℕ, b ≤ β ∧ Odd β ∧ g = redm ℓ m (Lr ℓ r β)}

/-! ## `(r, ℓ) = (2, 19)` -/

/-- **`L_2(1) ∉ Λ^odd(2,3,1)` at `ℓ = 19`.** -/
theorem blmt_2_19 : Ψ 19 (Lr 19 2 1) ∉ LamOdd 19 2 3 := Cert2_19.L1_not_mem

theorem blmt_2_19_redm : redm 19 1 (Lr 19 2 1) ∉ LamOddm 19 2 1 3 := Cert2_19.L1_not_mem

theorem blmt_2_19_not_bijOn : ¬ Set.BijOn (Xbar 19 2) (LamOdd 19 2 1) (LamOdd 19 2 3) :=
  Cert2_19.not_bijOn

theorem blmt_2_19_chain (k : ℕ) :
    Ψ 19 (Lr 19 2 (2 * k + 3)) = C ((14 : ZMod 19) ^ k) * Ψ 19 (Lr 19 2 3) := by
  simpa using Cert2_19.odd_chain k

/-- **Partition form, `(2,19)`**: `p₂(19^{2k+3} m − 2e) ≡ 14^k p₂(19³ m − 2e₃) (mod 19)` … -/
theorem blmt_2_19_partition (k m : ℕ) :
    ((prZ 2 ((19 : ℤ) ^ (2 * (k + 1) + 1) * m - 2 * eB 19 (2 * (k + 1) + 1)) : ℤ) : ZMod 19) =
      (14 : ZMod 19) ^ k * ((prZ 2 ((19 : ℤ) ^ (2 * 1 + 1) * m - 2 * eB 19 (2 * 1 + 1)) : ℤ) : ZMod 19) := by
  have h := (Ψ_rel_iff 19 Cert2_19.h24 2 (k + 1) 1 ((14 : ZMod 19) ^ k)).1
    (by rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]; exact blmt_2_19_chain k) m
  exact_mod_cast h

/-- … **but `p₂(19 m − 2e₁)` is not a fixed multiple of `p₂(19³ m − 2e₃)` mod 19.** -/
theorem blmt_2_19_partition_b1 : ¬ ∃ a : ZMod 19, ∀ m : ℕ,
    ((prZ 2 ((19 : ℤ) ^ (2 * 0 + 1) * m - 2 * eB 19 (2 * 0 + 1)) : ℤ) : ZMod 19) =
      a * ((prZ 2 ((19 : ℤ) ^ (2 * 1 + 1) * m - 2 * eB 19 (2 * 1 + 1)) : ℤ) : ZMod 19) := by
  rintro ⟨a, ha⟩
  have h := (Ψ_rel_iff 19 Cert2_19.h24 2 0 1 a).2 (fun m => by exact_mod_cast ha m)
  apply blmt_2_19
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, h, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, le_rfl, by decide, rfl⟩)

/-! ## `(r, ℓ) = (4, 17)` -/

/-- **`L_4(1) ∉ Λ^odd(4,3,1)` at `ℓ = 17`.** -/
theorem blmt_4_17 : Ψ 17 (Lr 17 4 1) ∉ LamOdd 17 4 3 := Cert4_17.L1_not_mem

theorem blmt_4_17_redm : redm 17 1 (Lr 17 4 1) ∉ LamOddm 17 4 1 3 := Cert4_17.L1_not_mem

theorem blmt_4_17_not_bijOn : ¬ Set.BijOn (Xbar 17 4) (LamOdd 17 4 1) (LamOdd 17 4 3) :=
  Cert4_17.not_bijOn

theorem blmt_4_17_chain (k : ℕ) :
    Ψ 17 (Lr 17 4 (2 * k + 3)) = C ((13 : ZMod 17) ^ k) * Ψ 17 (Lr 17 4 3) := by
  simpa using Cert4_17.odd_chain k

theorem blmt_4_17_partition (k m : ℕ) :
    ((prZ 4 ((17 : ℤ) ^ (2 * (k + 1) + 1) * m - 4 * eB 17 (2 * (k + 1) + 1)) : ℤ) : ZMod 17) =
      (13 : ZMod 17) ^ k * ((prZ 4 ((17 : ℤ) ^ (2 * 1 + 1) * m - 4 * eB 17 (2 * 1 + 1)) : ℤ) : ZMod 17) := by
  have h := (Ψ_rel_iff 17 Cert4_17.h24 4 (k + 1) 1 ((13 : ZMod 17) ^ k)).1
    (by rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]; exact blmt_4_17_chain k) m
  exact_mod_cast h

theorem blmt_4_17_partition_b1 : ¬ ∃ a : ZMod 17, ∀ m : ℕ,
    ((prZ 4 ((17 : ℤ) ^ (2 * 0 + 1) * m - 4 * eB 17 (2 * 0 + 1)) : ℤ) : ZMod 17) =
      a * ((prZ 4 ((17 : ℤ) ^ (2 * 1 + 1) * m - 4 * eB 17 (2 * 1 + 1)) : ℤ) : ZMod 17) := by
  rintro ⟨a, ha⟩
  have h := (Ψ_rel_iff 17 Cert4_17.h24 4 0 1 a).2 (fun m => by exact_mod_cast ha m)
  apply blmt_4_17
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, h, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, le_rfl, by decide, rfl⟩)

end BLMT

#print axioms BLMT.blmt_2_19
#print axioms BLMT.blmt_2_19_redm
#print axioms BLMT.blmt_2_19_not_bijOn
#print axioms BLMT.blmt_2_19_chain
#print axioms BLMT.blmt_2_19_partition
#print axioms BLMT.blmt_2_19_partition_b1
#print axioms BLMT.blmt_4_17
#print axioms BLMT.blmt_4_17_redm
#print axioms BLMT.blmt_4_17_not_bijOn
#print axioms BLMT.blmt_4_17_chain
#print axioms BLMT.blmt_4_17_partition
#print axioms BLMT.blmt_4_17_partition_b1
#print axioms BLMT.Lr_eq_partition
