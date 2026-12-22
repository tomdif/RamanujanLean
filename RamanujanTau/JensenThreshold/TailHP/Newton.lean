/-
# The Newton forward-difference identity in degrees 6, 7, 8 and 9
-/
import RamanujanTau.JensenThreshold.TailHP.Box2

set_option autoImplicit false

namespace JensenThreshold.TailHP

open Finset

theorem newton6 : NewtonId 6 := by
  intro w Z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

theorem newton7 : NewtonId 7 := by
  intro w Z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

theorem newton8 : NewtonId 8 := by
  intro w Z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

theorem newton9 : NewtonId 9 := by
  intro w Z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

end JensenThreshold.TailHP
