/-
# The degree-11 tail, via the high-precision checker

`jensen11_tail : JensenTail 11 5800`, by `tail_of_boxes` (in `TailHP/Tail9`) with the boxes of `TailHP/Data11`.
-/
import RamanujanTau.JensenThreshold.TailHP.Tail10
import RamanujanTau.JensenThreshold.TailHP.Check11

set_option autoImplicit false

namespace JensenThreshold.TailHP

open Finset

theorem newton11 : NewtonId 11 := by
  intro w Z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

/-- **The degree-11 tail**: `J^{11,n}` is hyperbolic for every `n ≥ 5800`. -/
theorem jensen11_tail : JensenTail 11 5800 :=
  tail_of_boxes newton11 boxes11 tmax11 boxes11_ok cover11_ok (by decide) (by decide) (by norm_num)
    (by norm_num [tmax11])

end JensenThreshold.TailHP
