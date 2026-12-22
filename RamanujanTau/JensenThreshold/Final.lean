/-
# The exact Jensen thresholds `N(6) = 610`, `N(7) = 908`, `N(8) = 1269`, `N(9) = 1701`, `N(10) = 2210` and `N(11) = 2787` for the partition function, unconditionally

* `jensen6_tail : JensenTail 6 1259` and `jensen7_tail : JensenTail 7 1676`: the analytic tail. The proof uses
  the Lean-proved Rademacher/Lehmer bound `|p(n) − Mmain n| ≤ Kc e^{U/2}` (`Rademacher.p_sub_main_le`), Taylor
  bounds along the derivative chain of `log Mmain`, the Leibniz chain for `e^φ`, and a kernel-checked
  fixed-point interval certificate over 16 (d = 6), 25 (d = 7), 36 (d = 8), 58 (d = 9), 95 (d = 10) and 166 (d = 11) boxes in `t₀ = U(n)^{-1/2}`
  (d ≥ 9 uses the copy `TailHP` of the checker with resolution `2^-320`, see `TailHP/Tail9`). The last box
  `t₀ ∈ [0, ·]` covers all large `n`.
* Combined with the kernel-checked finite ranges (`jensen6_finite`, `jensen7_finite`) and the Laguerre
  failures (`jensen6_fails`, `jensen7_fails`).
-/
import RamanujanTau.JensenThreshold.Tail.Cover
import RamanujanTau.JensenThreshold.Tail.Check6
import RamanujanTau.JensenThreshold.Tail.Check7
import RamanujanTau.JensenThreshold.Tail.Check8
import RamanujanTau.JensenThreshold.TailHP.Tail11
import RamanujanTau.JensenThreshold.Jensen6
import RamanujanTau.JensenThreshold.Jensen7
import RamanujanTau.JensenThreshold.Jensen8
import RamanujanTau.JensenThreshold.Jensen9
import RamanujanTau.JensenThreshold.Jensen10
import RamanujanTau.JensenThreshold.Jensen11

set_option autoImplicit false

namespace JensenThreshold

open Tail Rademacher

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

/-- **The degree-6 tail**: `J^{6,n}` is hyperbolic for every `n ≥ 1259`. -/
theorem jensen6_tail : JensenTail 6 1259 :=
  tail_of_boxes newton6 boxes6 tmax6 boxes6_ok cover6_ok (by decide) (by decide) (by norm_num)
    (by norm_num [tmax6])

/-- **The degree-7 tail**: `J^{7,n}` is hyperbolic for every `n ≥ 1676`. -/
theorem jensen7_tail : JensenTail 7 1676 :=
  tail_of_boxes newton7 boxes7 tmax7 boxes7_ok cover7_ok (by decide) (by decide) (by norm_num)
    (by norm_num [tmax7])

/-- **The degree-8 tail**: `J^{8,n}` is hyperbolic for every `n ≥ 2300`. -/
theorem jensen8_tail : JensenTail 8 2300 :=
  tail_of_boxes newton8 boxes8 tmax8 boxes8_ok cover8_ok (by decide) (by decide) (by norm_num)
    (by norm_num [tmax8])

/-- **The degree-9 tail**: `J^{9,n}` is hyperbolic for every `n ≥ 3065`. -/
theorem jensen9_tail : JensenTail 9 3065 :=
  TailHP.jensen9_tail

/-- **The degree-10 tail**: `J^{10,n}` is hyperbolic for every `n ≥ 4400`. -/
theorem jensen10_tail : JensenTail 10 4400 :=
  TailHP.jensen10_tail

/-- **The degree-11 tail**: `J^{11,n}` is hyperbolic for every `n ≥ 5800`. -/
theorem jensen11_tail : JensenTail 11 5800 :=
  TailHP.jensen11_tail

/-- **`N(6) = 610`**: `J^{6,n}(X) = Σ_{j≤6} C(6,j) p(n+j) X^j` has only real roots for every `n ≥ 610`,
and `J^{6,609}` does not. -/
theorem jensen6_threshold_unconditional :
    (∀ n, 610 ≤ n → Hyperbolic (jensen 6 n)) ∧ ¬ Hyperbolic (jensen 6 609) :=
  jensen6_threshold jensen6_tail

/-- **`N(7) = 908`**: `J^{7,n}` has only real roots for every `n ≥ 908`, and `J^{7,907}` does not. -/
theorem jensen7_threshold_unconditional :
    (∀ n, 908 ≤ n → Hyperbolic (jensen 7 n)) ∧ ¬ Hyperbolic (jensen 7 907) :=
  jensen7_threshold jensen7_tail

/-- **`N(8) = 1269`**: `J^{8,n}` has only real roots for every `n ≥ 1269`, and `J^{8,1268}` does not. -/
theorem jensen8_threshold_unconditional :
    (∀ n, 1269 ≤ n → Hyperbolic (jensen 8 n)) ∧ ¬ Hyperbolic (jensen 8 1268) :=
  jensen8_threshold jensen8_tail

/-- **`N(9) = 1701`**: `J^{9,n}` has only real roots for every `n ≥ 1701`, and `J^{9,1700}` does not. -/
theorem jensen9_threshold_unconditional :
    (∀ n, 1701 ≤ n → Hyperbolic (jensen 9 n)) ∧ ¬ Hyperbolic (jensen 9 1700) :=
  jensen9_threshold jensen9_tail

/-- **`N(10) = 2210`**: `J^{10,n}` has only real roots for every `n ≥ 2210`, and `J^{10,2209}` does not. -/
theorem jensen10_threshold_unconditional :
    (∀ n, 2210 ≤ n → Hyperbolic (jensen 10 n)) ∧ ¬ Hyperbolic (jensen 10 2209) :=
  jensen10_threshold jensen10_tail

/-- **`N(11) = 2787`**: `J^{11,n}` has only real roots for every `n ≥ 2787`, and `J^{11,2786}` does not. -/
theorem jensen11_threshold_unconditional :
    (∀ n, 2787 ≤ n → Hyperbolic (jensen 11 n)) ∧ ¬ Hyperbolic (jensen 11 2786) :=
  jensen11_threshold jensen11_tail

end JensenThreshold
