/-
# Degree-10 Jensen polynomials of p(n): finite range and last failure, by kernel computation

* `jensen10_finite` : `J^{10,n}` is hyperbolic for every `2210 ≤ n ≤ 4399` (sign-alternation certificates).
* `jensen10_fails`  : `J^{10,2209}` is not hyperbolic (Laguerre's inequality fails at `x = −42/43`).
* `jensen10_threshold` : given the named tail hypothesis `JensenTail 10 4400` (proved on paper with certified
  interval arithmetic, `scripts/jensen/tail_cert.py`, `docs/JENSEN_THRESHOLDS.md`), `J^{d,n}` is hyperbolic for
  all `n ≥ 2210` and not at `n = 2209`.
The table `p(0..4409)` is computed once by the kernel (`tab10_spec`) and then used as a literal.
-/
import RamanujanTau.JensenThreshold.Cert
import RamanujanTau.JensenThreshold.Data10

set_option autoImplicit false

namespace JensenThreshold

theorem seg10_0 : iterPT 239 0 ⟨1, true⟩ 200 = ⟨tab10_s1, true⟩ := by decide +kernel

theorem seg10_1 : iterPT 239 200 ⟨tab10_s1, true⟩ 200 = ⟨tab10_s2, true⟩ := by decide +kernel

theorem seg10_2 : iterPT 239 400 ⟨tab10_s2, true⟩ 200 = ⟨tab10_s3, true⟩ := by decide +kernel

theorem seg10_3 : iterPT 239 600 ⟨tab10_s3, true⟩ 200 = ⟨tab10_s4, true⟩ := by decide +kernel

theorem seg10_4 : iterPT 239 800 ⟨tab10_s4, true⟩ 200 = ⟨tab10_s5, true⟩ := by decide +kernel

theorem seg10_5 : iterPT 239 1000 ⟨tab10_s5, true⟩ 200 = ⟨tab10_s6, true⟩ := by decide +kernel

theorem seg10_6 : iterPT 239 1200 ⟨tab10_s6, true⟩ 200 = ⟨tab10_s7, true⟩ := by decide +kernel

theorem seg10_7 : iterPT 239 1400 ⟨tab10_s7, true⟩ 200 = ⟨tab10_s8, true⟩ := by decide +kernel

theorem seg10_8 : iterPT 239 1600 ⟨tab10_s8, true⟩ 200 = ⟨tab10_s9, true⟩ := by decide +kernel

theorem seg10_9 : iterPT 239 1800 ⟨tab10_s9, true⟩ 200 = ⟨tab10_s10, true⟩ := by decide +kernel

theorem seg10_10 : iterPT 239 2000 ⟨tab10_s10, true⟩ 200 = ⟨tab10_s11, true⟩ := by decide +kernel

theorem seg10_11 : iterPT 239 2200 ⟨tab10_s11, true⟩ 200 = ⟨tab10_s12, true⟩ := by decide +kernel

theorem seg10_12 : iterPT 239 2400 ⟨tab10_s12, true⟩ 200 = ⟨tab10_s13, true⟩ := by decide +kernel

theorem seg10_13 : iterPT 239 2600 ⟨tab10_s13, true⟩ 200 = ⟨tab10_s14, true⟩ := by decide +kernel

theorem seg10_14 : iterPT 239 2800 ⟨tab10_s14, true⟩ 200 = ⟨tab10_s15, true⟩ := by decide +kernel

theorem seg10_15 : iterPT 239 3000 ⟨tab10_s15, true⟩ 200 = ⟨tab10_s16, true⟩ := by decide +kernel

theorem seg10_16 : iterPT 239 3200 ⟨tab10_s16, true⟩ 200 = ⟨tab10_s17, true⟩ := by decide +kernel

theorem seg10_17 : iterPT 239 3400 ⟨tab10_s17, true⟩ 200 = ⟨tab10_s18, true⟩ := by decide +kernel

theorem seg10_18 : iterPT 239 3600 ⟨tab10_s18, true⟩ 200 = ⟨tab10_s19, true⟩ := by decide +kernel

theorem seg10_19 : iterPT 239 3800 ⟨tab10_s19, true⟩ 200 = ⟨tab10_s20, true⟩ := by decide +kernel

theorem seg10_20 : iterPT 239 4000 ⟨tab10_s20, true⟩ 200 = ⟨tab10_s21, true⟩ := by decide +kernel

theorem seg10_21 : iterPT 239 4200 ⟨tab10_s21, true⟩ 200 = ⟨tab10_s22, true⟩ := by decide +kernel

theorem seg10_22 : iterPT 239 4400 ⟨tab10_s22, true⟩ 9 = ⟨tab10, true⟩ := by decide +kernel

theorem tab10_eq : ptP 239 4409 = ⟨tab10, true⟩ := by
  have h0 : ptP 239 0 = ⟨1, true⟩ := rfl
  have h1 : ptP 239 200 = ⟨tab10_s1, true⟩ := ptP_of_seg (by norm_num) h0 seg10_0
  have h2 : ptP 239 400 = ⟨tab10_s2, true⟩ := ptP_of_seg (by norm_num) h1 seg10_1
  have h3 : ptP 239 600 = ⟨tab10_s3, true⟩ := ptP_of_seg (by norm_num) h2 seg10_2
  have h4 : ptP 239 800 = ⟨tab10_s4, true⟩ := ptP_of_seg (by norm_num) h3 seg10_3
  have h5 : ptP 239 1000 = ⟨tab10_s5, true⟩ := ptP_of_seg (by norm_num) h4 seg10_4
  have h6 : ptP 239 1200 = ⟨tab10_s6, true⟩ := ptP_of_seg (by norm_num) h5 seg10_5
  have h7 : ptP 239 1400 = ⟨tab10_s7, true⟩ := ptP_of_seg (by norm_num) h6 seg10_6
  have h8 : ptP 239 1600 = ⟨tab10_s8, true⟩ := ptP_of_seg (by norm_num) h7 seg10_7
  have h9 : ptP 239 1800 = ⟨tab10_s9, true⟩ := ptP_of_seg (by norm_num) h8 seg10_8
  have h10 : ptP 239 2000 = ⟨tab10_s10, true⟩ := ptP_of_seg (by norm_num) h9 seg10_9
  have h11 : ptP 239 2200 = ⟨tab10_s11, true⟩ := ptP_of_seg (by norm_num) h10 seg10_10
  have h12 : ptP 239 2400 = ⟨tab10_s12, true⟩ := ptP_of_seg (by norm_num) h11 seg10_11
  have h13 : ptP 239 2600 = ⟨tab10_s13, true⟩ := ptP_of_seg (by norm_num) h12 seg10_12
  have h14 : ptP 239 2800 = ⟨tab10_s14, true⟩ := ptP_of_seg (by norm_num) h13 seg10_13
  have h15 : ptP 239 3000 = ⟨tab10_s15, true⟩ := ptP_of_seg (by norm_num) h14 seg10_14
  have h16 : ptP 239 3200 = ⟨tab10_s16, true⟩ := ptP_of_seg (by norm_num) h15 seg10_15
  have h17 : ptP 239 3400 = ⟨tab10_s17, true⟩ := ptP_of_seg (by norm_num) h16 seg10_16
  have h18 : ptP 239 3600 = ⟨tab10_s18, true⟩ := ptP_of_seg (by norm_num) h17 seg10_17
  have h19 : ptP 239 3800 = ⟨tab10_s19, true⟩ := ptP_of_seg (by norm_num) h18 seg10_18
  have h20 : ptP 239 4000 = ⟨tab10_s20, true⟩ := ptP_of_seg (by norm_num) h19 seg10_19
  have h21 : ptP 239 4200 = ⟨tab10_s21, true⟩ := ptP_of_seg (by norm_num) h20 seg10_20
  have h22 : ptP 239 4400 = ⟨tab10_s22, true⟩ := ptP_of_seg (by norm_num) h21 seg10_21
  have h23 : ptP 239 4409 = ⟨tab10, true⟩ := ptP_of_seg (by norm_num) h22 seg10_22
  exact h23

theorem tab10_spec : (ptP 239 4409).T = tab10 ∧ (ptP 239 4409).ok = true := by
  rw [tab10_eq]; exact ⟨rfl, rfl⟩

lemma look10 {m : ℕ} (hm : m ≤ 4409) : look 239 tab10 m = pc m := by
  rw [← tab10_spec.1]; exact ptP_spec (by norm_num) tab10_spec.2 hm

lemma hyp10_of_check {n : ℕ} (hn : n + 10 ≤ 4409) (pts : List (ℕ × ℕ))
    (h : checkPts 239 tab10 10 n pts = true) : Hyperbolic (jensen 10 n) := by
  rw [← tab10_spec.1] at h
  exact hyperbolic_of_checkPts (by norm_num) tab10_spec.2 hn pts h

theorem chunk10_0 : checkAll 239 tab10 10 2210 certs10_0 = true := by decide +kernel

theorem len10_0 : certs10_0.length = 100 := by decide +kernel

theorem jensen10_range0 {n : ℕ} (h1 : 2210 ≤ n) (h2 : n < 2310) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_0 2210 chunk10_0 (n - 2210) (by rw [len10_0]; omega)
  rw [show 2210 + (n - 2210) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_1 : checkAll 239 tab10 10 2310 certs10_1 = true := by decide +kernel

theorem len10_1 : certs10_1.length = 100 := by decide +kernel

theorem jensen10_range1 {n : ℕ} (h1 : 2310 ≤ n) (h2 : n < 2410) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_1 2310 chunk10_1 (n - 2310) (by rw [len10_1]; omega)
  rw [show 2310 + (n - 2310) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_2 : checkAll 239 tab10 10 2410 certs10_2 = true := by decide +kernel

theorem len10_2 : certs10_2.length = 100 := by decide +kernel

theorem jensen10_range2 {n : ℕ} (h1 : 2410 ≤ n) (h2 : n < 2510) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_2 2410 chunk10_2 (n - 2410) (by rw [len10_2]; omega)
  rw [show 2410 + (n - 2410) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_3 : checkAll 239 tab10 10 2510 certs10_3 = true := by decide +kernel

theorem len10_3 : certs10_3.length = 100 := by decide +kernel

theorem jensen10_range3 {n : ℕ} (h1 : 2510 ≤ n) (h2 : n < 2610) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_3 2510 chunk10_3 (n - 2510) (by rw [len10_3]; omega)
  rw [show 2510 + (n - 2510) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_4 : checkAll 239 tab10 10 2610 certs10_4 = true := by decide +kernel

theorem len10_4 : certs10_4.length = 100 := by decide +kernel

theorem jensen10_range4 {n : ℕ} (h1 : 2610 ≤ n) (h2 : n < 2710) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_4 2610 chunk10_4 (n - 2610) (by rw [len10_4]; omega)
  rw [show 2610 + (n - 2610) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_5 : checkAll 239 tab10 10 2710 certs10_5 = true := by decide +kernel

theorem len10_5 : certs10_5.length = 100 := by decide +kernel

theorem jensen10_range5 {n : ℕ} (h1 : 2710 ≤ n) (h2 : n < 2810) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_5 2710 chunk10_5 (n - 2710) (by rw [len10_5]; omega)
  rw [show 2710 + (n - 2710) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_6 : checkAll 239 tab10 10 2810 certs10_6 = true := by decide +kernel

theorem len10_6 : certs10_6.length = 100 := by decide +kernel

theorem jensen10_range6 {n : ℕ} (h1 : 2810 ≤ n) (h2 : n < 2910) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_6 2810 chunk10_6 (n - 2810) (by rw [len10_6]; omega)
  rw [show 2810 + (n - 2810) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_7 : checkAll 239 tab10 10 2910 certs10_7 = true := by decide +kernel

theorem len10_7 : certs10_7.length = 100 := by decide +kernel

theorem jensen10_range7 {n : ℕ} (h1 : 2910 ≤ n) (h2 : n < 3010) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_7 2910 chunk10_7 (n - 2910) (by rw [len10_7]; omega)
  rw [show 2910 + (n - 2910) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_8 : checkAll 239 tab10 10 3010 certs10_8 = true := by decide +kernel

theorem len10_8 : certs10_8.length = 100 := by decide +kernel

theorem jensen10_range8 {n : ℕ} (h1 : 3010 ≤ n) (h2 : n < 3110) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_8 3010 chunk10_8 (n - 3010) (by rw [len10_8]; omega)
  rw [show 3010 + (n - 3010) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_9 : checkAll 239 tab10 10 3110 certs10_9 = true := by decide +kernel

theorem len10_9 : certs10_9.length = 100 := by decide +kernel

theorem jensen10_range9 {n : ℕ} (h1 : 3110 ≤ n) (h2 : n < 3210) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_9 3110 chunk10_9 (n - 3110) (by rw [len10_9]; omega)
  rw [show 3110 + (n - 3110) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_10 : checkAll 239 tab10 10 3210 certs10_10 = true := by decide +kernel

theorem len10_10 : certs10_10.length = 100 := by decide +kernel

theorem jensen10_range10 {n : ℕ} (h1 : 3210 ≤ n) (h2 : n < 3310) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_10 3210 chunk10_10 (n - 3210) (by rw [len10_10]; omega)
  rw [show 3210 + (n - 3210) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_11 : checkAll 239 tab10 10 3310 certs10_11 = true := by decide +kernel

theorem len10_11 : certs10_11.length = 100 := by decide +kernel

theorem jensen10_range11 {n : ℕ} (h1 : 3310 ≤ n) (h2 : n < 3410) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_11 3310 chunk10_11 (n - 3310) (by rw [len10_11]; omega)
  rw [show 3310 + (n - 3310) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_12 : checkAll 239 tab10 10 3410 certs10_12 = true := by decide +kernel

theorem len10_12 : certs10_12.length = 100 := by decide +kernel

theorem jensen10_range12 {n : ℕ} (h1 : 3410 ≤ n) (h2 : n < 3510) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_12 3410 chunk10_12 (n - 3410) (by rw [len10_12]; omega)
  rw [show 3410 + (n - 3410) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_13 : checkAll 239 tab10 10 3510 certs10_13 = true := by decide +kernel

theorem len10_13 : certs10_13.length = 100 := by decide +kernel

theorem jensen10_range13 {n : ℕ} (h1 : 3510 ≤ n) (h2 : n < 3610) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_13 3510 chunk10_13 (n - 3510) (by rw [len10_13]; omega)
  rw [show 3510 + (n - 3510) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_14 : checkAll 239 tab10 10 3610 certs10_14 = true := by decide +kernel

theorem len10_14 : certs10_14.length = 100 := by decide +kernel

theorem jensen10_range14 {n : ℕ} (h1 : 3610 ≤ n) (h2 : n < 3710) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_14 3610 chunk10_14 (n - 3610) (by rw [len10_14]; omega)
  rw [show 3610 + (n - 3610) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_15 : checkAll 239 tab10 10 3710 certs10_15 = true := by decide +kernel

theorem len10_15 : certs10_15.length = 100 := by decide +kernel

theorem jensen10_range15 {n : ℕ} (h1 : 3710 ≤ n) (h2 : n < 3810) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_15 3710 chunk10_15 (n - 3710) (by rw [len10_15]; omega)
  rw [show 3710 + (n - 3710) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_16 : checkAll 239 tab10 10 3810 certs10_16 = true := by decide +kernel

theorem len10_16 : certs10_16.length = 100 := by decide +kernel

theorem jensen10_range16 {n : ℕ} (h1 : 3810 ≤ n) (h2 : n < 3910) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_16 3810 chunk10_16 (n - 3810) (by rw [len10_16]; omega)
  rw [show 3810 + (n - 3810) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_17 : checkAll 239 tab10 10 3910 certs10_17 = true := by decide +kernel

theorem len10_17 : certs10_17.length = 100 := by decide +kernel

theorem jensen10_range17 {n : ℕ} (h1 : 3910 ≤ n) (h2 : n < 4010) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_17 3910 chunk10_17 (n - 3910) (by rw [len10_17]; omega)
  rw [show 3910 + (n - 3910) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_18 : checkAll 239 tab10 10 4010 certs10_18 = true := by decide +kernel

theorem len10_18 : certs10_18.length = 100 := by decide +kernel

theorem jensen10_range18 {n : ℕ} (h1 : 4010 ≤ n) (h2 : n < 4110) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_18 4010 chunk10_18 (n - 4010) (by rw [len10_18]; omega)
  rw [show 4010 + (n - 4010) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_19 : checkAll 239 tab10 10 4110 certs10_19 = true := by decide +kernel

theorem len10_19 : certs10_19.length = 100 := by decide +kernel

theorem jensen10_range19 {n : ℕ} (h1 : 4110 ≤ n) (h2 : n < 4210) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_19 4110 chunk10_19 (n - 4110) (by rw [len10_19]; omega)
  rw [show 4110 + (n - 4110) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_20 : checkAll 239 tab10 10 4210 certs10_20 = true := by decide +kernel

theorem len10_20 : certs10_20.length = 100 := by decide +kernel

theorem jensen10_range20 {n : ℕ} (h1 : 4210 ≤ n) (h2 : n < 4310) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_20 4210 chunk10_20 (n - 4210) (by rw [len10_20]; omega)
  rw [show 4210 + (n - 4210) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem chunk10_21 : checkAll 239 tab10 10 4310 certs10_21 = true := by decide +kernel

theorem len10_21 : certs10_21.length = 90 := by decide +kernel

theorem jensen10_range21 {n : ℕ} (h1 : 4310 ≤ n) (h2 : n < 4400) : Hyperbolic (jensen 10 n) := by
  have := checkAll_spec certs10_21 4310 chunk10_21 (n - 4310) (by rw [len10_21]; omega)
  rw [show 4310 + (n - 4310) = n by omega] at this
  exact hyp10_of_check (by omega) _ this

theorem jensen10_finite {n : ℕ} (h1 : 2210 ≤ n) (h2 : n ≤ 4399) : Hyperbolic (jensen 10 n) := by
  rcases Nat.lt_or_ge n 2310 with c0 | c0
  · exact jensen10_range0 (by omega) c0
  rcases Nat.lt_or_ge n 2410 with c1 | c1
  · exact jensen10_range1 (by omega) c1
  rcases Nat.lt_or_ge n 2510 with c2 | c2
  · exact jensen10_range2 (by omega) c2
  rcases Nat.lt_or_ge n 2610 with c3 | c3
  · exact jensen10_range3 (by omega) c3
  rcases Nat.lt_or_ge n 2710 with c4 | c4
  · exact jensen10_range4 (by omega) c4
  rcases Nat.lt_or_ge n 2810 with c5 | c5
  · exact jensen10_range5 (by omega) c5
  rcases Nat.lt_or_ge n 2910 with c6 | c6
  · exact jensen10_range6 (by omega) c6
  rcases Nat.lt_or_ge n 3010 with c7 | c7
  · exact jensen10_range7 (by omega) c7
  rcases Nat.lt_or_ge n 3110 with c8 | c8
  · exact jensen10_range8 (by omega) c8
  rcases Nat.lt_or_ge n 3210 with c9 | c9
  · exact jensen10_range9 (by omega) c9
  rcases Nat.lt_or_ge n 3310 with c10 | c10
  · exact jensen10_range10 (by omega) c10
  rcases Nat.lt_or_ge n 3410 with c11 | c11
  · exact jensen10_range11 (by omega) c11
  rcases Nat.lt_or_ge n 3510 with c12 | c12
  · exact jensen10_range12 (by omega) c12
  rcases Nat.lt_or_ge n 3610 with c13 | c13
  · exact jensen10_range13 (by omega) c13
  rcases Nat.lt_or_ge n 3710 with c14 | c14
  · exact jensen10_range14 (by omega) c14
  rcases Nat.lt_or_ge n 3810 with c15 | c15
  · exact jensen10_range15 (by omega) c15
  rcases Nat.lt_or_ge n 3910 with c16 | c16
  · exact jensen10_range16 (by omega) c16
  rcases Nat.lt_or_ge n 4010 with c17 | c17
  · exact jensen10_range17 (by omega) c17
  rcases Nat.lt_or_ge n 4110 with c18 | c18
  · exact jensen10_range18 (by omega) c18
  rcases Nat.lt_or_ge n 4210 with c19 | c19
  · exact jensen10_range19 (by omega) c19
  rcases Nat.lt_or_ge n 4310 with c20 | c20
  · exact jensen10_range20 (by omega) c20
  exact jensen10_range21 (by omega) (by omega)

theorem jensen10_fails : ¬ Hyperbolic (jensen 10 2209) := by
  have h : lagOK 239 tab10 10 2209 lagPt10.1 lagPt10.2 = true := by decide +kernel
  rw [← tab10_spec.1] at h
  exact not_hyperbolic_of_lagOK (by norm_num) tab10_spec.2 (by norm_num) (by norm_num) _ _ h

/-- **Jensen threshold `N(10) = 2210`**, conditional only on the named tail hypothesis `JensenTail 10 4400`. -/
theorem jensen10_threshold (htail : JensenTail 10 4400) :
    (∀ n, 2210 ≤ n → Hyperbolic (jensen 10 n)) ∧ ¬ Hyperbolic (jensen 10 2209) := by
  refine ⟨fun n hn => ?_, jensen10_fails⟩
  rcases Nat.lt_or_ge n 4400 with h | h
  · exact jensen10_finite hn (by omega)
  · exact htail n h

end JensenThreshold
