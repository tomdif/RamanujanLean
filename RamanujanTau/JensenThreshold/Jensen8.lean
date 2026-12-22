/-
# Degree-8 Jensen polynomials of p(n): finite range and last failure, by kernel computation

* `jensen8_finite` : `J^{8,n}` is hyperbolic for every `1269 ≤ n ≤ 2299` (sign-alternation certificates).
* `jensen8_fails`  : `J^{8,1268}` is not hyperbolic (Laguerre's inequality fails at `x = −65/67`).
* `jensen8_threshold` : given the named tail hypothesis `JensenTail 8 2300` (proved on paper with certified
  interval arithmetic, `scripts/jensen/tail_cert.py`, `docs/JENSEN_THRESHOLDS.md`), `J^{d,n}` is hyperbolic for
  all `n ≥ 1269` and not at `n = 1268`.
The table `p(0..2307)` is computed once by the kernel (`tab8_spec`) and then used as a literal.
-/
import RamanujanTau.JensenThreshold.Cert
import RamanujanTau.JensenThreshold.Data8

set_option autoImplicit false

namespace JensenThreshold

theorem seg8_0 : iterPT 172 0 ⟨1, true⟩ 200 = ⟨tab8_s1, true⟩ := by decide +kernel

theorem seg8_1 : iterPT 172 200 ⟨tab8_s1, true⟩ 200 = ⟨tab8_s2, true⟩ := by decide +kernel

theorem seg8_2 : iterPT 172 400 ⟨tab8_s2, true⟩ 200 = ⟨tab8_s3, true⟩ := by decide +kernel

theorem seg8_3 : iterPT 172 600 ⟨tab8_s3, true⟩ 200 = ⟨tab8_s4, true⟩ := by decide +kernel

theorem seg8_4 : iterPT 172 800 ⟨tab8_s4, true⟩ 200 = ⟨tab8_s5, true⟩ := by decide +kernel

theorem seg8_5 : iterPT 172 1000 ⟨tab8_s5, true⟩ 200 = ⟨tab8_s6, true⟩ := by decide +kernel

theorem seg8_6 : iterPT 172 1200 ⟨tab8_s6, true⟩ 200 = ⟨tab8_s7, true⟩ := by decide +kernel

theorem seg8_7 : iterPT 172 1400 ⟨tab8_s7, true⟩ 200 = ⟨tab8_s8, true⟩ := by decide +kernel

theorem seg8_8 : iterPT 172 1600 ⟨tab8_s8, true⟩ 200 = ⟨tab8_s9, true⟩ := by decide +kernel

theorem seg8_9 : iterPT 172 1800 ⟨tab8_s9, true⟩ 200 = ⟨tab8_s10, true⟩ := by decide +kernel

theorem seg8_10 : iterPT 172 2000 ⟨tab8_s10, true⟩ 200 = ⟨tab8_s11, true⟩ := by decide +kernel

theorem seg8_11 : iterPT 172 2200 ⟨tab8_s11, true⟩ 107 = ⟨tab8, true⟩ := by decide +kernel

theorem tab8_eq : ptP 172 2307 = ⟨tab8, true⟩ := by
  have h0 : ptP 172 0 = ⟨1, true⟩ := rfl
  have h1 : ptP 172 200 = ⟨tab8_s1, true⟩ := ptP_of_seg (by norm_num) h0 seg8_0
  have h2 : ptP 172 400 = ⟨tab8_s2, true⟩ := ptP_of_seg (by norm_num) h1 seg8_1
  have h3 : ptP 172 600 = ⟨tab8_s3, true⟩ := ptP_of_seg (by norm_num) h2 seg8_2
  have h4 : ptP 172 800 = ⟨tab8_s4, true⟩ := ptP_of_seg (by norm_num) h3 seg8_3
  have h5 : ptP 172 1000 = ⟨tab8_s5, true⟩ := ptP_of_seg (by norm_num) h4 seg8_4
  have h6 : ptP 172 1200 = ⟨tab8_s6, true⟩ := ptP_of_seg (by norm_num) h5 seg8_5
  have h7 : ptP 172 1400 = ⟨tab8_s7, true⟩ := ptP_of_seg (by norm_num) h6 seg8_6
  have h8 : ptP 172 1600 = ⟨tab8_s8, true⟩ := ptP_of_seg (by norm_num) h7 seg8_7
  have h9 : ptP 172 1800 = ⟨tab8_s9, true⟩ := ptP_of_seg (by norm_num) h8 seg8_8
  have h10 : ptP 172 2000 = ⟨tab8_s10, true⟩ := ptP_of_seg (by norm_num) h9 seg8_9
  have h11 : ptP 172 2200 = ⟨tab8_s11, true⟩ := ptP_of_seg (by norm_num) h10 seg8_10
  have h12 : ptP 172 2307 = ⟨tab8, true⟩ := ptP_of_seg (by norm_num) h11 seg8_11
  exact h12

theorem tab8_spec : (ptP 172 2307).T = tab8 ∧ (ptP 172 2307).ok = true := by
  rw [tab8_eq]; exact ⟨rfl, rfl⟩

lemma look8 {m : ℕ} (hm : m ≤ 2307) : look 172 tab8 m = pc m := by
  rw [← tab8_spec.1]; exact ptP_spec (by norm_num) tab8_spec.2 hm

lemma hyp8_of_check {n : ℕ} (hn : n + 8 ≤ 2307) (pts : List (ℕ × ℕ))
    (h : checkPts 172 tab8 8 n pts = true) : Hyperbolic (jensen 8 n) := by
  rw [← tab8_spec.1] at h
  exact hyperbolic_of_checkPts (by norm_num) tab8_spec.2 hn pts h

theorem chunk8_0 : checkAll 172 tab8 8 1269 certs8_0 = true := by decide +kernel

theorem len8_0 : certs8_0.length = 100 := by decide +kernel

theorem jensen8_range0 {n : ℕ} (h1 : 1269 ≤ n) (h2 : n < 1369) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_0 1269 chunk8_0 (n - 1269) (by rw [len8_0]; omega)
  rw [show 1269 + (n - 1269) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_1 : checkAll 172 tab8 8 1369 certs8_1 = true := by decide +kernel

theorem len8_1 : certs8_1.length = 100 := by decide +kernel

theorem jensen8_range1 {n : ℕ} (h1 : 1369 ≤ n) (h2 : n < 1469) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_1 1369 chunk8_1 (n - 1369) (by rw [len8_1]; omega)
  rw [show 1369 + (n - 1369) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_2 : checkAll 172 tab8 8 1469 certs8_2 = true := by decide +kernel

theorem len8_2 : certs8_2.length = 100 := by decide +kernel

theorem jensen8_range2 {n : ℕ} (h1 : 1469 ≤ n) (h2 : n < 1569) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_2 1469 chunk8_2 (n - 1469) (by rw [len8_2]; omega)
  rw [show 1469 + (n - 1469) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_3 : checkAll 172 tab8 8 1569 certs8_3 = true := by decide +kernel

theorem len8_3 : certs8_3.length = 100 := by decide +kernel

theorem jensen8_range3 {n : ℕ} (h1 : 1569 ≤ n) (h2 : n < 1669) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_3 1569 chunk8_3 (n - 1569) (by rw [len8_3]; omega)
  rw [show 1569 + (n - 1569) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_4 : checkAll 172 tab8 8 1669 certs8_4 = true := by decide +kernel

theorem len8_4 : certs8_4.length = 100 := by decide +kernel

theorem jensen8_range4 {n : ℕ} (h1 : 1669 ≤ n) (h2 : n < 1769) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_4 1669 chunk8_4 (n - 1669) (by rw [len8_4]; omega)
  rw [show 1669 + (n - 1669) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_5 : checkAll 172 tab8 8 1769 certs8_5 = true := by decide +kernel

theorem len8_5 : certs8_5.length = 100 := by decide +kernel

theorem jensen8_range5 {n : ℕ} (h1 : 1769 ≤ n) (h2 : n < 1869) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_5 1769 chunk8_5 (n - 1769) (by rw [len8_5]; omega)
  rw [show 1769 + (n - 1769) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_6 : checkAll 172 tab8 8 1869 certs8_6 = true := by decide +kernel

theorem len8_6 : certs8_6.length = 100 := by decide +kernel

theorem jensen8_range6 {n : ℕ} (h1 : 1869 ≤ n) (h2 : n < 1969) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_6 1869 chunk8_6 (n - 1869) (by rw [len8_6]; omega)
  rw [show 1869 + (n - 1869) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_7 : checkAll 172 tab8 8 1969 certs8_7 = true := by decide +kernel

theorem len8_7 : certs8_7.length = 100 := by decide +kernel

theorem jensen8_range7 {n : ℕ} (h1 : 1969 ≤ n) (h2 : n < 2069) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_7 1969 chunk8_7 (n - 1969) (by rw [len8_7]; omega)
  rw [show 1969 + (n - 1969) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_8 : checkAll 172 tab8 8 2069 certs8_8 = true := by decide +kernel

theorem len8_8 : certs8_8.length = 100 := by decide +kernel

theorem jensen8_range8 {n : ℕ} (h1 : 2069 ≤ n) (h2 : n < 2169) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_8 2069 chunk8_8 (n - 2069) (by rw [len8_8]; omega)
  rw [show 2069 + (n - 2069) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_9 : checkAll 172 tab8 8 2169 certs8_9 = true := by decide +kernel

theorem len8_9 : certs8_9.length = 100 := by decide +kernel

theorem jensen8_range9 {n : ℕ} (h1 : 2169 ≤ n) (h2 : n < 2269) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_9 2169 chunk8_9 (n - 2169) (by rw [len8_9]; omega)
  rw [show 2169 + (n - 2169) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem chunk8_10 : checkAll 172 tab8 8 2269 certs8_10 = true := by decide +kernel

theorem len8_10 : certs8_10.length = 31 := by decide +kernel

theorem jensen8_range10 {n : ℕ} (h1 : 2269 ≤ n) (h2 : n < 2300) : Hyperbolic (jensen 8 n) := by
  have := checkAll_spec certs8_10 2269 chunk8_10 (n - 2269) (by rw [len8_10]; omega)
  rw [show 2269 + (n - 2269) = n by omega] at this
  exact hyp8_of_check (by omega) _ this

theorem jensen8_finite {n : ℕ} (h1 : 1269 ≤ n) (h2 : n ≤ 2299) : Hyperbolic (jensen 8 n) := by
  rcases Nat.lt_or_ge n 1369 with c0 | c0
  · exact jensen8_range0 (by omega) c0
  rcases Nat.lt_or_ge n 1469 with c1 | c1
  · exact jensen8_range1 (by omega) c1
  rcases Nat.lt_or_ge n 1569 with c2 | c2
  · exact jensen8_range2 (by omega) c2
  rcases Nat.lt_or_ge n 1669 with c3 | c3
  · exact jensen8_range3 (by omega) c3
  rcases Nat.lt_or_ge n 1769 with c4 | c4
  · exact jensen8_range4 (by omega) c4
  rcases Nat.lt_or_ge n 1869 with c5 | c5
  · exact jensen8_range5 (by omega) c5
  rcases Nat.lt_or_ge n 1969 with c6 | c6
  · exact jensen8_range6 (by omega) c6
  rcases Nat.lt_or_ge n 2069 with c7 | c7
  · exact jensen8_range7 (by omega) c7
  rcases Nat.lt_or_ge n 2169 with c8 | c8
  · exact jensen8_range8 (by omega) c8
  rcases Nat.lt_or_ge n 2269 with c9 | c9
  · exact jensen8_range9 (by omega) c9
  exact jensen8_range10 (by omega) (by omega)

theorem jensen8_fails : ¬ Hyperbolic (jensen 8 1268) := by
  have h : lagOK 172 tab8 8 1268 lagPt8.1 lagPt8.2 = true := by decide +kernel
  rw [← tab8_spec.1] at h
  exact not_hyperbolic_of_lagOK (by norm_num) tab8_spec.2 (by norm_num) (by norm_num) _ _ h

/-- **Jensen threshold `N(8) = 1269`**, conditional only on the named tail hypothesis `JensenTail 8 2300`. -/
theorem jensen8_threshold (htail : JensenTail 8 2300) :
    (∀ n, 1269 ≤ n → Hyperbolic (jensen 8 n)) ∧ ¬ Hyperbolic (jensen 8 1268) := by
  refine ⟨fun n hn => ?_, jensen8_fails⟩
  rcases Nat.lt_or_ge n 2300 with h | h
  · exact jensen8_finite hn (by omega)
  · exact htail n h

end JensenThreshold
