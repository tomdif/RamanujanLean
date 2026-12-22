/-
# The degree-9 tail, via the high-precision checker

`jensen9_tail : JensenTail 9 3065`. Same argument as `Final.tail_of_boxes`, run with the `TailHP` copy of the
tail checker (fixed-point resolution `2^-320` instead of `2^-192`). At `2^-192` the boxes nearest `t₀ = 0`
fail: the exponentially small error term rounds up to one unit and is then multiplied by `δ^{-k}`.
-/
import RamanujanTau.JensenThreshold.TailHP.Cover
import RamanujanTau.JensenThreshold.TailHP.Check9

set_option autoImplicit false

namespace JensenThreshold.TailHP

open Rademacher

/-- a contiguous box list, all boxes certified, covering `t₀ ≤ t_max`, gives the tail from `n₀`. -/
theorem tail_of_boxes {d K N : ℕ} (hNew : NewtonId d) (L : List BoxD) (tm : ℤ × ℤ)
    (hall : L.all (checkBox d K N) = true) (hcov : coverOK L tm = true) (hp : 0 < tm.1) (hq : 0 < tm.2)
    {n₀ : ℕ} (hn0 : 2 ≤ n₀) (hnum : tm.2 ^ 4 * 720000000000 ≤ 2 * 314159 ^ 2 * (24 * (n₀ : ℤ) - 1) * tm.1 ^ 4) :
    JensenTail d n₀ := by
  intro n hn
  have ht := t0_le_tmax hp hq (by omega) hnum hn
  obtain ⟨B, hBmem, h1, h2⟩ := coverOK_spec L tm hcov hq (t0v (uk 1 n)) (t0v_nonneg _) ht
  have hc := (List.all_eq_true.mp hall) B hBmem
  exact box_sound hNew hc (by omega) h1 h2

/-- **The degree-9 tail**: `J^{9,n}` is hyperbolic for every `n ≥ 3065`. -/
theorem jensen9_tail : JensenTail 9 3065 :=
  tail_of_boxes newton9 boxes9 tmax9 boxes9_ok cover9_ok (by decide) (by decide) (by norm_num)
    (by norm_num [tmax9])

end JensenThreshold.TailHP
