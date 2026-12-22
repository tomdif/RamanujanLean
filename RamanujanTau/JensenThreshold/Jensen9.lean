/-
# Degree-9 Jensen polynomials of p(n): finite range and last failure, by kernel computation

* `jensen9_finite` : `J^{9,n}` is hyperbolic for every `1701 ≤ n ≤ 3064` (sign-alternation certificates).
* `jensen9_fails`  : `J^{9,1700}` is not hyperbolic (Laguerre's inequality fails at `x = −635/653`).
* `jensen9_threshold` : given the named tail hypothesis `JensenTail 9 3065` (proved on paper with certified
  interval arithmetic, `scripts/jensen/tail_cert.py`, `docs/JENSEN_THRESHOLDS.md`), `J^{d,n}` is hyperbolic for
  all `n ≥ 1701` and not at `n = 1700`.
The table `p(0..3073)` is computed once by the kernel (`tab9_spec`) and then used as a literal.
-/
import RamanujanTau.JensenThreshold.Cert
import RamanujanTau.JensenThreshold.Data9

set_option autoImplicit false

namespace JensenThreshold

theorem seg9_0 : iterPT 199 0 ⟨1, true⟩ 200 = ⟨tab9_s1, true⟩ := by decide +kernel

theorem seg9_1 : iterPT 199 200 ⟨tab9_s1, true⟩ 200 = ⟨tab9_s2, true⟩ := by decide +kernel

theorem seg9_2 : iterPT 199 400 ⟨tab9_s2, true⟩ 200 = ⟨tab9_s3, true⟩ := by decide +kernel

theorem seg9_3 : iterPT 199 600 ⟨tab9_s3, true⟩ 200 = ⟨tab9_s4, true⟩ := by decide +kernel

theorem seg9_4 : iterPT 199 800 ⟨tab9_s4, true⟩ 200 = ⟨tab9_s5, true⟩ := by decide +kernel

theorem seg9_5 : iterPT 199 1000 ⟨tab9_s5, true⟩ 200 = ⟨tab9_s6, true⟩ := by decide +kernel

theorem seg9_6 : iterPT 199 1200 ⟨tab9_s6, true⟩ 200 = ⟨tab9_s7, true⟩ := by decide +kernel

theorem seg9_7 : iterPT 199 1400 ⟨tab9_s7, true⟩ 200 = ⟨tab9_s8, true⟩ := by decide +kernel

theorem seg9_8 : iterPT 199 1600 ⟨tab9_s8, true⟩ 200 = ⟨tab9_s9, true⟩ := by decide +kernel

theorem seg9_9 : iterPT 199 1800 ⟨tab9_s9, true⟩ 200 = ⟨tab9_s10, true⟩ := by decide +kernel

theorem seg9_10 : iterPT 199 2000 ⟨tab9_s10, true⟩ 200 = ⟨tab9_s11, true⟩ := by decide +kernel

theorem seg9_11 : iterPT 199 2200 ⟨tab9_s11, true⟩ 200 = ⟨tab9_s12, true⟩ := by decide +kernel

theorem seg9_12 : iterPT 199 2400 ⟨tab9_s12, true⟩ 200 = ⟨tab9_s13, true⟩ := by decide +kernel

theorem seg9_13 : iterPT 199 2600 ⟨tab9_s13, true⟩ 200 = ⟨tab9_s14, true⟩ := by decide +kernel

theorem seg9_14 : iterPT 199 2800 ⟨tab9_s14, true⟩ 200 = ⟨tab9_s15, true⟩ := by decide +kernel

theorem seg9_15 : iterPT 199 3000 ⟨tab9_s15, true⟩ 73 = ⟨tab9, true⟩ := by decide +kernel

theorem tab9_eq : ptP 199 3073 = ⟨tab9, true⟩ := by
  have h0 : ptP 199 0 = ⟨1, true⟩ := rfl
  have h1 : ptP 199 200 = ⟨tab9_s1, true⟩ := ptP_of_seg (by norm_num) h0 seg9_0
  have h2 : ptP 199 400 = ⟨tab9_s2, true⟩ := ptP_of_seg (by norm_num) h1 seg9_1
  have h3 : ptP 199 600 = ⟨tab9_s3, true⟩ := ptP_of_seg (by norm_num) h2 seg9_2
  have h4 : ptP 199 800 = ⟨tab9_s4, true⟩ := ptP_of_seg (by norm_num) h3 seg9_3
  have h5 : ptP 199 1000 = ⟨tab9_s5, true⟩ := ptP_of_seg (by norm_num) h4 seg9_4
  have h6 : ptP 199 1200 = ⟨tab9_s6, true⟩ := ptP_of_seg (by norm_num) h5 seg9_5
  have h7 : ptP 199 1400 = ⟨tab9_s7, true⟩ := ptP_of_seg (by norm_num) h6 seg9_6
  have h8 : ptP 199 1600 = ⟨tab9_s8, true⟩ := ptP_of_seg (by norm_num) h7 seg9_7
  have h9 : ptP 199 1800 = ⟨tab9_s9, true⟩ := ptP_of_seg (by norm_num) h8 seg9_8
  have h10 : ptP 199 2000 = ⟨tab9_s10, true⟩ := ptP_of_seg (by norm_num) h9 seg9_9
  have h11 : ptP 199 2200 = ⟨tab9_s11, true⟩ := ptP_of_seg (by norm_num) h10 seg9_10
  have h12 : ptP 199 2400 = ⟨tab9_s12, true⟩ := ptP_of_seg (by norm_num) h11 seg9_11
  have h13 : ptP 199 2600 = ⟨tab9_s13, true⟩ := ptP_of_seg (by norm_num) h12 seg9_12
  have h14 : ptP 199 2800 = ⟨tab9_s14, true⟩ := ptP_of_seg (by norm_num) h13 seg9_13
  have h15 : ptP 199 3000 = ⟨tab9_s15, true⟩ := ptP_of_seg (by norm_num) h14 seg9_14
  have h16 : ptP 199 3073 = ⟨tab9, true⟩ := ptP_of_seg (by norm_num) h15 seg9_15
  exact h16

theorem tab9_spec : (ptP 199 3073).T = tab9 ∧ (ptP 199 3073).ok = true := by
  rw [tab9_eq]; exact ⟨rfl, rfl⟩

lemma look9 {m : ℕ} (hm : m ≤ 3073) : look 199 tab9 m = pc m := by
  rw [← tab9_spec.1]; exact ptP_spec (by norm_num) tab9_spec.2 hm

lemma hyp9_of_check {n : ℕ} (hn : n + 9 ≤ 3073) (pts : List (ℕ × ℕ))
    (h : checkPts 199 tab9 9 n pts = true) : Hyperbolic (jensen 9 n) := by
  rw [← tab9_spec.1] at h
  exact hyperbolic_of_checkPts (by norm_num) tab9_spec.2 hn pts h

theorem chunk9_0 : checkAll 199 tab9 9 1701 certs9_0 = true := by decide +kernel

theorem len9_0 : certs9_0.length = 100 := by decide +kernel

theorem jensen9_range0 {n : ℕ} (h1 : 1701 ≤ n) (h2 : n < 1801) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_0 1701 chunk9_0 (n - 1701) (by rw [len9_0]; omega)
  rw [show 1701 + (n - 1701) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_1 : checkAll 199 tab9 9 1801 certs9_1 = true := by decide +kernel

theorem len9_1 : certs9_1.length = 100 := by decide +kernel

theorem jensen9_range1 {n : ℕ} (h1 : 1801 ≤ n) (h2 : n < 1901) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_1 1801 chunk9_1 (n - 1801) (by rw [len9_1]; omega)
  rw [show 1801 + (n - 1801) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_2 : checkAll 199 tab9 9 1901 certs9_2 = true := by decide +kernel

theorem len9_2 : certs9_2.length = 100 := by decide +kernel

theorem jensen9_range2 {n : ℕ} (h1 : 1901 ≤ n) (h2 : n < 2001) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_2 1901 chunk9_2 (n - 1901) (by rw [len9_2]; omega)
  rw [show 1901 + (n - 1901) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_3 : checkAll 199 tab9 9 2001 certs9_3 = true := by decide +kernel

theorem len9_3 : certs9_3.length = 100 := by decide +kernel

theorem jensen9_range3 {n : ℕ} (h1 : 2001 ≤ n) (h2 : n < 2101) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_3 2001 chunk9_3 (n - 2001) (by rw [len9_3]; omega)
  rw [show 2001 + (n - 2001) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_4 : checkAll 199 tab9 9 2101 certs9_4 = true := by decide +kernel

theorem len9_4 : certs9_4.length = 100 := by decide +kernel

theorem jensen9_range4 {n : ℕ} (h1 : 2101 ≤ n) (h2 : n < 2201) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_4 2101 chunk9_4 (n - 2101) (by rw [len9_4]; omega)
  rw [show 2101 + (n - 2101) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_5 : checkAll 199 tab9 9 2201 certs9_5 = true := by decide +kernel

theorem len9_5 : certs9_5.length = 100 := by decide +kernel

theorem jensen9_range5 {n : ℕ} (h1 : 2201 ≤ n) (h2 : n < 2301) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_5 2201 chunk9_5 (n - 2201) (by rw [len9_5]; omega)
  rw [show 2201 + (n - 2201) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_6 : checkAll 199 tab9 9 2301 certs9_6 = true := by decide +kernel

theorem len9_6 : certs9_6.length = 100 := by decide +kernel

theorem jensen9_range6 {n : ℕ} (h1 : 2301 ≤ n) (h2 : n < 2401) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_6 2301 chunk9_6 (n - 2301) (by rw [len9_6]; omega)
  rw [show 2301 + (n - 2301) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_7 : checkAll 199 tab9 9 2401 certs9_7 = true := by decide +kernel

theorem len9_7 : certs9_7.length = 100 := by decide +kernel

theorem jensen9_range7 {n : ℕ} (h1 : 2401 ≤ n) (h2 : n < 2501) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_7 2401 chunk9_7 (n - 2401) (by rw [len9_7]; omega)
  rw [show 2401 + (n - 2401) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_8 : checkAll 199 tab9 9 2501 certs9_8 = true := by decide +kernel

theorem len9_8 : certs9_8.length = 100 := by decide +kernel

theorem jensen9_range8 {n : ℕ} (h1 : 2501 ≤ n) (h2 : n < 2601) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_8 2501 chunk9_8 (n - 2501) (by rw [len9_8]; omega)
  rw [show 2501 + (n - 2501) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_9 : checkAll 199 tab9 9 2601 certs9_9 = true := by decide +kernel

theorem len9_9 : certs9_9.length = 100 := by decide +kernel

theorem jensen9_range9 {n : ℕ} (h1 : 2601 ≤ n) (h2 : n < 2701) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_9 2601 chunk9_9 (n - 2601) (by rw [len9_9]; omega)
  rw [show 2601 + (n - 2601) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_10 : checkAll 199 tab9 9 2701 certs9_10 = true := by decide +kernel

theorem len9_10 : certs9_10.length = 100 := by decide +kernel

theorem jensen9_range10 {n : ℕ} (h1 : 2701 ≤ n) (h2 : n < 2801) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_10 2701 chunk9_10 (n - 2701) (by rw [len9_10]; omega)
  rw [show 2701 + (n - 2701) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_11 : checkAll 199 tab9 9 2801 certs9_11 = true := by decide +kernel

theorem len9_11 : certs9_11.length = 100 := by decide +kernel

theorem jensen9_range11 {n : ℕ} (h1 : 2801 ≤ n) (h2 : n < 2901) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_11 2801 chunk9_11 (n - 2801) (by rw [len9_11]; omega)
  rw [show 2801 + (n - 2801) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_12 : checkAll 199 tab9 9 2901 certs9_12 = true := by decide +kernel

theorem len9_12 : certs9_12.length = 100 := by decide +kernel

theorem jensen9_range12 {n : ℕ} (h1 : 2901 ≤ n) (h2 : n < 3001) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_12 2901 chunk9_12 (n - 2901) (by rw [len9_12]; omega)
  rw [show 2901 + (n - 2901) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem chunk9_13 : checkAll 199 tab9 9 3001 certs9_13 = true := by decide +kernel

theorem len9_13 : certs9_13.length = 64 := by decide +kernel

theorem jensen9_range13 {n : ℕ} (h1 : 3001 ≤ n) (h2 : n < 3065) : Hyperbolic (jensen 9 n) := by
  have := checkAll_spec certs9_13 3001 chunk9_13 (n - 3001) (by rw [len9_13]; omega)
  rw [show 3001 + (n - 3001) = n by omega] at this
  exact hyp9_of_check (by omega) _ this

theorem jensen9_finite {n : ℕ} (h1 : 1701 ≤ n) (h2 : n ≤ 3064) : Hyperbolic (jensen 9 n) := by
  rcases Nat.lt_or_ge n 1801 with c0 | c0
  · exact jensen9_range0 (by omega) c0
  rcases Nat.lt_or_ge n 1901 with c1 | c1
  · exact jensen9_range1 (by omega) c1
  rcases Nat.lt_or_ge n 2001 with c2 | c2
  · exact jensen9_range2 (by omega) c2
  rcases Nat.lt_or_ge n 2101 with c3 | c3
  · exact jensen9_range3 (by omega) c3
  rcases Nat.lt_or_ge n 2201 with c4 | c4
  · exact jensen9_range4 (by omega) c4
  rcases Nat.lt_or_ge n 2301 with c5 | c5
  · exact jensen9_range5 (by omega) c5
  rcases Nat.lt_or_ge n 2401 with c6 | c6
  · exact jensen9_range6 (by omega) c6
  rcases Nat.lt_or_ge n 2501 with c7 | c7
  · exact jensen9_range7 (by omega) c7
  rcases Nat.lt_or_ge n 2601 with c8 | c8
  · exact jensen9_range8 (by omega) c8
  rcases Nat.lt_or_ge n 2701 with c9 | c9
  · exact jensen9_range9 (by omega) c9
  rcases Nat.lt_or_ge n 2801 with c10 | c10
  · exact jensen9_range10 (by omega) c10
  rcases Nat.lt_or_ge n 2901 with c11 | c11
  · exact jensen9_range11 (by omega) c11
  rcases Nat.lt_or_ge n 3001 with c12 | c12
  · exact jensen9_range12 (by omega) c12
  exact jensen9_range13 (by omega) (by omega)

theorem jensen9_fails : ¬ Hyperbolic (jensen 9 1700) := by
  have h : lagOK 199 tab9 9 1700 lagPt9.1 lagPt9.2 = true := by decide +kernel
  rw [← tab9_spec.1] at h
  exact not_hyperbolic_of_lagOK (by norm_num) tab9_spec.2 (by norm_num) (by norm_num) _ _ h

/-- **Jensen threshold `N(9) = 1701`**, conditional only on the named tail hypothesis `JensenTail 9 3065`. -/
theorem jensen9_threshold (htail : JensenTail 9 3065) :
    (∀ n, 1701 ≤ n → Hyperbolic (jensen 9 n)) ∧ ¬ Hyperbolic (jensen 9 1700) := by
  refine ⟨fun n hn => ?_, jensen9_fails⟩
  rcases Nat.lt_or_ge n 3065 with h | h
  · exact jensen9_finite hn (by omega)
  · exact htail n h

end JensenThreshold
