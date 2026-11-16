import RamanujanTau.BLMT.Chain

/-!
# Helpers for the per-case BLMT certificates

Monomials `Δ^j E₄^a` (integral level-one forms of weight `12j + 4a`) and list bookkeeping for
`F ↦ C e * F` and `F + C e * G`.
-/

set_option autoImplicit false

namespace BLMT
open PowerSeries BoylanWebb RamanujanTau

/-- the monomial `Δ^j E₄^a`. -/
noncomputable def mon (j a : ℕ) : PowerSeries ℤ := Dz ^ j * Mod691.p4 ^ a

lemma form_mon (j a : ℕ) : IntForm ((12 * j + 4 * a : ℕ) : ℤ) (mon j a) :=
  ((IntForm.disc.pow j).mul (IntForm.E4.pow a)).cast (by push_cast; ring)

lemma form_Dz_pow (j : ℕ) : IntForm ((12 * j : ℕ) : ℤ) (Dz ^ j) :=
  (IntForm.disc.pow j).cast (by push_cast; ring)

lemma cusp_Dz_pow {j : ℕ} (hj : 1 ≤ j) : coeff 0 (Dz ^ j) = 0 := by
  simpa using coeff_zero_Dz_pow hj 1

variable {p d : ℕ}

lemma Cg_pow_zero (F : PowerSeries ℤ) : Cg p d (F ^ 0) (toPS [1]) :=
  Cg.of_eq (by rw [pow_zero, toPS_cons, toPS_nil]; simp)

lemma Cg_pow_one {F : PowerSeries ℤ} {l : List ℤ} (h : Cg p d F (toPS l)) : Cg p d (F ^ 1) (toPS l) := by
  rwa [pow_one]

lemma Cg_pow_add {F : PowerSeries ℤ} {a b : ℕ} {la lb : List ℤ} (ha : Cg p d (F ^ a) (toPS la))
    (hb : Cg p d (F ^ b) (toPS lb)) : Cg p d (F ^ (a + b)) (toPS (tmul p d la lb)) := by
  rw [pow_add]; exact Cg_tmul ha hb

lemma Cg_smul {F : PowerSeries ℤ} {l : List ℤ} (h : Cg p d F (toPS l)) (e : ℤ) :
    Cg p d (C e * F) (toPS (red p (scaleList e l))) := by
  refine ((Cg.refl (C e)).mul h).trans ?_
  rw [← toPS_scaleList]
  exact (Cg_red _).symm

lemma Cg_add_smul {F G : PowerSeries ℤ} {la lb : List ℤ} (hF : Cg p d F (toPS la))
    (hG : Cg p d G (toPS lb)) (e : ℤ) :
    Cg p d (F + C e * G) (toPS (red p (addList la (scaleList e lb)))) := by
  refine (hF.add ((Cg.refl (C e)).mul hG)).trans ?_
  rw [← toPS_scaleList, ← toPS_addList]
  exact (Cg_red _).symm

end BLMT
