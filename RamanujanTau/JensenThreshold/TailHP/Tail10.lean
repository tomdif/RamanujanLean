/-
# The degree-10 tail, via the high-precision checker

`jensen10_tail : JensenTail 10 4400`, by `tail_of_boxes` (in `TailHP/Tail9`) with the boxes of `TailHP/Data10`.
-/
import RamanujanTau.JensenThreshold.TailHP.Tail9
import RamanujanTau.JensenThreshold.TailHP.Check10

set_option autoImplicit false

namespace JensenThreshold.TailHP

open Finset

theorem newton10 : NewtonId 10 := by
  intro w Z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

/-- **The degree-10 tail**: `J^{10,n}` is hyperbolic for every `n ≥ 4400`. -/
theorem jensen10_tail : JensenTail 10 4400 :=
  tail_of_boxes newton10 boxes10 tmax10 boxes10_ok cover10_ok (by decide) (by decide) (by norm_num)
    (by norm_num [tmax10])

end JensenThreshold.TailHP
