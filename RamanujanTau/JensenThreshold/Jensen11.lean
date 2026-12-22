/-
# Degree-11 Jensen polynomials of p(n): finite range and last failure, by kernel computation

* `jensen11_finite` : `J^{11,n}` is hyperbolic for every `2787 ≤ n ≤ 5799` (sign-alternation certificates).
* `jensen11_fails`  : `J^{11,2786}` is not hyperbolic (Laguerre's inequality fails at `x = −97/99`).
* `jensen11_threshold` : given the named tail hypothesis `JensenTail 11 5800` (proved on paper with certified
  interval arithmetic, `scripts/jensen/tail_cert.py`, `docs/JENSEN_THRESHOLDS.md`), `J^{d,n}` is hyperbolic for
  all `n ≥ 2787` and not at `n = 2786`.
The table `p(0..5810)` is computed once by the kernel (`tab11_spec`) and then used as a literal.
-/
import RamanujanTau.JensenThreshold.Cert
import RamanujanTau.JensenThreshold.Data11

set_option autoImplicit false

namespace JensenThreshold

theorem seg11_0 : iterPT 275 0 ⟨1, true⟩ 200 = ⟨tab11_s1, true⟩ := by decide +kernel

theorem seg11_1 : iterPT 275 200 ⟨tab11_s1, true⟩ 200 = ⟨tab11_s2, true⟩ := by decide +kernel

theorem seg11_2 : iterPT 275 400 ⟨tab11_s2, true⟩ 200 = ⟨tab11_s3, true⟩ := by decide +kernel

theorem seg11_3 : iterPT 275 600 ⟨tab11_s3, true⟩ 200 = ⟨tab11_s4, true⟩ := by decide +kernel

theorem seg11_4 : iterPT 275 800 ⟨tab11_s4, true⟩ 200 = ⟨tab11_s5, true⟩ := by decide +kernel

theorem seg11_5 : iterPT 275 1000 ⟨tab11_s5, true⟩ 200 = ⟨tab11_s6, true⟩ := by decide +kernel

theorem seg11_6 : iterPT 275 1200 ⟨tab11_s6, true⟩ 200 = ⟨tab11_s7, true⟩ := by decide +kernel

theorem seg11_7 : iterPT 275 1400 ⟨tab11_s7, true⟩ 200 = ⟨tab11_s8, true⟩ := by decide +kernel

theorem seg11_8 : iterPT 275 1600 ⟨tab11_s8, true⟩ 200 = ⟨tab11_s9, true⟩ := by decide +kernel

theorem seg11_9 : iterPT 275 1800 ⟨tab11_s9, true⟩ 200 = ⟨tab11_s10, true⟩ := by decide +kernel

theorem seg11_10 : iterPT 275 2000 ⟨tab11_s10, true⟩ 200 = ⟨tab11_s11, true⟩ := by decide +kernel

theorem seg11_11 : iterPT 275 2200 ⟨tab11_s11, true⟩ 200 = ⟨tab11_s12, true⟩ := by decide +kernel

theorem seg11_12 : iterPT 275 2400 ⟨tab11_s12, true⟩ 200 = ⟨tab11_s13, true⟩ := by decide +kernel

theorem seg11_13 : iterPT 275 2600 ⟨tab11_s13, true⟩ 200 = ⟨tab11_s14, true⟩ := by decide +kernel

theorem seg11_14 : iterPT 275 2800 ⟨tab11_s14, true⟩ 200 = ⟨tab11_s15, true⟩ := by decide +kernel

theorem seg11_15 : iterPT 275 3000 ⟨tab11_s15, true⟩ 200 = ⟨tab11_s16, true⟩ := by decide +kernel

theorem seg11_16 : iterPT 275 3200 ⟨tab11_s16, true⟩ 200 = ⟨tab11_s17, true⟩ := by decide +kernel

theorem seg11_17 : iterPT 275 3400 ⟨tab11_s17, true⟩ 200 = ⟨tab11_s18, true⟩ := by decide +kernel

theorem seg11_18 : iterPT 275 3600 ⟨tab11_s18, true⟩ 200 = ⟨tab11_s19, true⟩ := by decide +kernel

theorem seg11_19 : iterPT 275 3800 ⟨tab11_s19, true⟩ 200 = ⟨tab11_s20, true⟩ := by decide +kernel

theorem seg11_20 : iterPT 275 4000 ⟨tab11_s20, true⟩ 200 = ⟨tab11_s21, true⟩ := by decide +kernel

theorem seg11_21 : iterPT 275 4200 ⟨tab11_s21, true⟩ 200 = ⟨tab11_s22, true⟩ := by decide +kernel

theorem seg11_22 : iterPT 275 4400 ⟨tab11_s22, true⟩ 200 = ⟨tab11_s23, true⟩ := by decide +kernel

theorem seg11_23 : iterPT 275 4600 ⟨tab11_s23, true⟩ 200 = ⟨tab11_s24, true⟩ := by decide +kernel

theorem seg11_24 : iterPT 275 4800 ⟨tab11_s24, true⟩ 200 = ⟨tab11_s25, true⟩ := by decide +kernel

theorem seg11_25 : iterPT 275 5000 ⟨tab11_s25, true⟩ 200 = ⟨tab11_s26, true⟩ := by decide +kernel

theorem seg11_26 : iterPT 275 5200 ⟨tab11_s26, true⟩ 200 = ⟨tab11_s27, true⟩ := by decide +kernel

theorem seg11_27 : iterPT 275 5400 ⟨tab11_s27, true⟩ 200 = ⟨tab11_s28, true⟩ := by decide +kernel

theorem seg11_28 : iterPT 275 5600 ⟨tab11_s28, true⟩ 200 = ⟨tab11_s29, true⟩ := by decide +kernel

theorem seg11_29 : iterPT 275 5800 ⟨tab11_s29, true⟩ 10 = ⟨tab11, true⟩ := by decide +kernel

theorem tab11_eq : ptP 275 5810 = ⟨tab11, true⟩ := by
  have h0 : ptP 275 0 = ⟨1, true⟩ := rfl
  have h1 : ptP 275 200 = ⟨tab11_s1, true⟩ := ptP_of_seg (by norm_num) h0 seg11_0
  have h2 : ptP 275 400 = ⟨tab11_s2, true⟩ := ptP_of_seg (by norm_num) h1 seg11_1
  have h3 : ptP 275 600 = ⟨tab11_s3, true⟩ := ptP_of_seg (by norm_num) h2 seg11_2
  have h4 : ptP 275 800 = ⟨tab11_s4, true⟩ := ptP_of_seg (by norm_num) h3 seg11_3
  have h5 : ptP 275 1000 = ⟨tab11_s5, true⟩ := ptP_of_seg (by norm_num) h4 seg11_4
  have h6 : ptP 275 1200 = ⟨tab11_s6, true⟩ := ptP_of_seg (by norm_num) h5 seg11_5
  have h7 : ptP 275 1400 = ⟨tab11_s7, true⟩ := ptP_of_seg (by norm_num) h6 seg11_6
  have h8 : ptP 275 1600 = ⟨tab11_s8, true⟩ := ptP_of_seg (by norm_num) h7 seg11_7
  have h9 : ptP 275 1800 = ⟨tab11_s9, true⟩ := ptP_of_seg (by norm_num) h8 seg11_8
  have h10 : ptP 275 2000 = ⟨tab11_s10, true⟩ := ptP_of_seg (by norm_num) h9 seg11_9
  have h11 : ptP 275 2200 = ⟨tab11_s11, true⟩ := ptP_of_seg (by norm_num) h10 seg11_10
  have h12 : ptP 275 2400 = ⟨tab11_s12, true⟩ := ptP_of_seg (by norm_num) h11 seg11_11
  have h13 : ptP 275 2600 = ⟨tab11_s13, true⟩ := ptP_of_seg (by norm_num) h12 seg11_12
  have h14 : ptP 275 2800 = ⟨tab11_s14, true⟩ := ptP_of_seg (by norm_num) h13 seg11_13
  have h15 : ptP 275 3000 = ⟨tab11_s15, true⟩ := ptP_of_seg (by norm_num) h14 seg11_14
  have h16 : ptP 275 3200 = ⟨tab11_s16, true⟩ := ptP_of_seg (by norm_num) h15 seg11_15
  have h17 : ptP 275 3400 = ⟨tab11_s17, true⟩ := ptP_of_seg (by norm_num) h16 seg11_16
  have h18 : ptP 275 3600 = ⟨tab11_s18, true⟩ := ptP_of_seg (by norm_num) h17 seg11_17
  have h19 : ptP 275 3800 = ⟨tab11_s19, true⟩ := ptP_of_seg (by norm_num) h18 seg11_18
  have h20 : ptP 275 4000 = ⟨tab11_s20, true⟩ := ptP_of_seg (by norm_num) h19 seg11_19
  have h21 : ptP 275 4200 = ⟨tab11_s21, true⟩ := ptP_of_seg (by norm_num) h20 seg11_20
  have h22 : ptP 275 4400 = ⟨tab11_s22, true⟩ := ptP_of_seg (by norm_num) h21 seg11_21
  have h23 : ptP 275 4600 = ⟨tab11_s23, true⟩ := ptP_of_seg (by norm_num) h22 seg11_22
  have h24 : ptP 275 4800 = ⟨tab11_s24, true⟩ := ptP_of_seg (by norm_num) h23 seg11_23
  have h25 : ptP 275 5000 = ⟨tab11_s25, true⟩ := ptP_of_seg (by norm_num) h24 seg11_24
  have h26 : ptP 275 5200 = ⟨tab11_s26, true⟩ := ptP_of_seg (by norm_num) h25 seg11_25
  have h27 : ptP 275 5400 = ⟨tab11_s27, true⟩ := ptP_of_seg (by norm_num) h26 seg11_26
  have h28 : ptP 275 5600 = ⟨tab11_s28, true⟩ := ptP_of_seg (by norm_num) h27 seg11_27
  have h29 : ptP 275 5800 = ⟨tab11_s29, true⟩ := ptP_of_seg (by norm_num) h28 seg11_28
  have h30 : ptP 275 5810 = ⟨tab11, true⟩ := ptP_of_seg (by norm_num) h29 seg11_29
  exact h30

theorem tab11_spec : (ptP 275 5810).T = tab11 ∧ (ptP 275 5810).ok = true := by
  rw [tab11_eq]; exact ⟨rfl, rfl⟩

lemma look11 {m : ℕ} (hm : m ≤ 5810) : look 275 tab11 m = pc m := by
  rw [← tab11_spec.1]; exact ptP_spec (by norm_num) tab11_spec.2 hm

lemma hyp11_of_check {n : ℕ} (hn : n + 11 ≤ 5810) (pts : List (ℕ × ℕ))
    (h : checkPts 275 tab11 11 n pts = true) : Hyperbolic (jensen 11 n) := by
  rw [← tab11_spec.1] at h
  exact hyperbolic_of_checkPts (by norm_num) tab11_spec.2 hn pts h

theorem chunk11_0 : checkAll 275 tab11 11 2787 certs11_0 = true := by decide +kernel

theorem len11_0 : certs11_0.length = 100 := by decide +kernel

theorem jensen11_range0 {n : ℕ} (h1 : 2787 ≤ n) (h2 : n < 2887) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_0 2787 chunk11_0 (n - 2787) (by rw [len11_0]; omega)
  rw [show 2787 + (n - 2787) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_1 : checkAll 275 tab11 11 2887 certs11_1 = true := by decide +kernel

theorem len11_1 : certs11_1.length = 100 := by decide +kernel

theorem jensen11_range1 {n : ℕ} (h1 : 2887 ≤ n) (h2 : n < 2987) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_1 2887 chunk11_1 (n - 2887) (by rw [len11_1]; omega)
  rw [show 2887 + (n - 2887) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_2 : checkAll 275 tab11 11 2987 certs11_2 = true := by decide +kernel

theorem len11_2 : certs11_2.length = 100 := by decide +kernel

theorem jensen11_range2 {n : ℕ} (h1 : 2987 ≤ n) (h2 : n < 3087) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_2 2987 chunk11_2 (n - 2987) (by rw [len11_2]; omega)
  rw [show 2987 + (n - 2987) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_3 : checkAll 275 tab11 11 3087 certs11_3 = true := by decide +kernel

theorem len11_3 : certs11_3.length = 100 := by decide +kernel

theorem jensen11_range3 {n : ℕ} (h1 : 3087 ≤ n) (h2 : n < 3187) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_3 3087 chunk11_3 (n - 3087) (by rw [len11_3]; omega)
  rw [show 3087 + (n - 3087) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_4 : checkAll 275 tab11 11 3187 certs11_4 = true := by decide +kernel

theorem len11_4 : certs11_4.length = 100 := by decide +kernel

theorem jensen11_range4 {n : ℕ} (h1 : 3187 ≤ n) (h2 : n < 3287) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_4 3187 chunk11_4 (n - 3187) (by rw [len11_4]; omega)
  rw [show 3187 + (n - 3187) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_5 : checkAll 275 tab11 11 3287 certs11_5 = true := by decide +kernel

theorem len11_5 : certs11_5.length = 100 := by decide +kernel

theorem jensen11_range5 {n : ℕ} (h1 : 3287 ≤ n) (h2 : n < 3387) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_5 3287 chunk11_5 (n - 3287) (by rw [len11_5]; omega)
  rw [show 3287 + (n - 3287) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_6 : checkAll 275 tab11 11 3387 certs11_6 = true := by decide +kernel

theorem len11_6 : certs11_6.length = 100 := by decide +kernel

theorem jensen11_range6 {n : ℕ} (h1 : 3387 ≤ n) (h2 : n < 3487) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_6 3387 chunk11_6 (n - 3387) (by rw [len11_6]; omega)
  rw [show 3387 + (n - 3387) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_7 : checkAll 275 tab11 11 3487 certs11_7 = true := by decide +kernel

theorem len11_7 : certs11_7.length = 100 := by decide +kernel

theorem jensen11_range7 {n : ℕ} (h1 : 3487 ≤ n) (h2 : n < 3587) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_7 3487 chunk11_7 (n - 3487) (by rw [len11_7]; omega)
  rw [show 3487 + (n - 3487) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_8 : checkAll 275 tab11 11 3587 certs11_8 = true := by decide +kernel

theorem len11_8 : certs11_8.length = 100 := by decide +kernel

theorem jensen11_range8 {n : ℕ} (h1 : 3587 ≤ n) (h2 : n < 3687) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_8 3587 chunk11_8 (n - 3587) (by rw [len11_8]; omega)
  rw [show 3587 + (n - 3587) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_9 : checkAll 275 tab11 11 3687 certs11_9 = true := by decide +kernel

theorem len11_9 : certs11_9.length = 100 := by decide +kernel

theorem jensen11_range9 {n : ℕ} (h1 : 3687 ≤ n) (h2 : n < 3787) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_9 3687 chunk11_9 (n - 3687) (by rw [len11_9]; omega)
  rw [show 3687 + (n - 3687) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_10 : checkAll 275 tab11 11 3787 certs11_10 = true := by decide +kernel

theorem len11_10 : certs11_10.length = 100 := by decide +kernel

theorem jensen11_range10 {n : ℕ} (h1 : 3787 ≤ n) (h2 : n < 3887) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_10 3787 chunk11_10 (n - 3787) (by rw [len11_10]; omega)
  rw [show 3787 + (n - 3787) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_11 : checkAll 275 tab11 11 3887 certs11_11 = true := by decide +kernel

theorem len11_11 : certs11_11.length = 100 := by decide +kernel

theorem jensen11_range11 {n : ℕ} (h1 : 3887 ≤ n) (h2 : n < 3987) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_11 3887 chunk11_11 (n - 3887) (by rw [len11_11]; omega)
  rw [show 3887 + (n - 3887) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_12 : checkAll 275 tab11 11 3987 certs11_12 = true := by decide +kernel

theorem len11_12 : certs11_12.length = 100 := by decide +kernel

theorem jensen11_range12 {n : ℕ} (h1 : 3987 ≤ n) (h2 : n < 4087) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_12 3987 chunk11_12 (n - 3987) (by rw [len11_12]; omega)
  rw [show 3987 + (n - 3987) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_13 : checkAll 275 tab11 11 4087 certs11_13 = true := by decide +kernel

theorem len11_13 : certs11_13.length = 100 := by decide +kernel

theorem jensen11_range13 {n : ℕ} (h1 : 4087 ≤ n) (h2 : n < 4187) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_13 4087 chunk11_13 (n - 4087) (by rw [len11_13]; omega)
  rw [show 4087 + (n - 4087) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_14 : checkAll 275 tab11 11 4187 certs11_14 = true := by decide +kernel

theorem len11_14 : certs11_14.length = 100 := by decide +kernel

theorem jensen11_range14 {n : ℕ} (h1 : 4187 ≤ n) (h2 : n < 4287) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_14 4187 chunk11_14 (n - 4187) (by rw [len11_14]; omega)
  rw [show 4187 + (n - 4187) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_15 : checkAll 275 tab11 11 4287 certs11_15 = true := by decide +kernel

theorem len11_15 : certs11_15.length = 100 := by decide +kernel

theorem jensen11_range15 {n : ℕ} (h1 : 4287 ≤ n) (h2 : n < 4387) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_15 4287 chunk11_15 (n - 4287) (by rw [len11_15]; omega)
  rw [show 4287 + (n - 4287) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_16 : checkAll 275 tab11 11 4387 certs11_16 = true := by decide +kernel

theorem len11_16 : certs11_16.length = 100 := by decide +kernel

theorem jensen11_range16 {n : ℕ} (h1 : 4387 ≤ n) (h2 : n < 4487) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_16 4387 chunk11_16 (n - 4387) (by rw [len11_16]; omega)
  rw [show 4387 + (n - 4387) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_17 : checkAll 275 tab11 11 4487 certs11_17 = true := by decide +kernel

theorem len11_17 : certs11_17.length = 100 := by decide +kernel

theorem jensen11_range17 {n : ℕ} (h1 : 4487 ≤ n) (h2 : n < 4587) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_17 4487 chunk11_17 (n - 4487) (by rw [len11_17]; omega)
  rw [show 4487 + (n - 4487) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_18 : checkAll 275 tab11 11 4587 certs11_18 = true := by decide +kernel

theorem len11_18 : certs11_18.length = 100 := by decide +kernel

theorem jensen11_range18 {n : ℕ} (h1 : 4587 ≤ n) (h2 : n < 4687) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_18 4587 chunk11_18 (n - 4587) (by rw [len11_18]; omega)
  rw [show 4587 + (n - 4587) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_19 : checkAll 275 tab11 11 4687 certs11_19 = true := by decide +kernel

theorem len11_19 : certs11_19.length = 100 := by decide +kernel

theorem jensen11_range19 {n : ℕ} (h1 : 4687 ≤ n) (h2 : n < 4787) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_19 4687 chunk11_19 (n - 4687) (by rw [len11_19]; omega)
  rw [show 4687 + (n - 4687) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_20 : checkAll 275 tab11 11 4787 certs11_20 = true := by decide +kernel

theorem len11_20 : certs11_20.length = 100 := by decide +kernel

theorem jensen11_range20 {n : ℕ} (h1 : 4787 ≤ n) (h2 : n < 4887) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_20 4787 chunk11_20 (n - 4787) (by rw [len11_20]; omega)
  rw [show 4787 + (n - 4787) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_21 : checkAll 275 tab11 11 4887 certs11_21 = true := by decide +kernel

theorem len11_21 : certs11_21.length = 100 := by decide +kernel

theorem jensen11_range21 {n : ℕ} (h1 : 4887 ≤ n) (h2 : n < 4987) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_21 4887 chunk11_21 (n - 4887) (by rw [len11_21]; omega)
  rw [show 4887 + (n - 4887) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_22 : checkAll 275 tab11 11 4987 certs11_22 = true := by decide +kernel

theorem len11_22 : certs11_22.length = 100 := by decide +kernel

theorem jensen11_range22 {n : ℕ} (h1 : 4987 ≤ n) (h2 : n < 5087) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_22 4987 chunk11_22 (n - 4987) (by rw [len11_22]; omega)
  rw [show 4987 + (n - 4987) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_23 : checkAll 275 tab11 11 5087 certs11_23 = true := by decide +kernel

theorem len11_23 : certs11_23.length = 100 := by decide +kernel

theorem jensen11_range23 {n : ℕ} (h1 : 5087 ≤ n) (h2 : n < 5187) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_23 5087 chunk11_23 (n - 5087) (by rw [len11_23]; omega)
  rw [show 5087 + (n - 5087) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_24 : checkAll 275 tab11 11 5187 certs11_24 = true := by decide +kernel

theorem len11_24 : certs11_24.length = 100 := by decide +kernel

theorem jensen11_range24 {n : ℕ} (h1 : 5187 ≤ n) (h2 : n < 5287) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_24 5187 chunk11_24 (n - 5187) (by rw [len11_24]; omega)
  rw [show 5187 + (n - 5187) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_25 : checkAll 275 tab11 11 5287 certs11_25 = true := by decide +kernel

theorem len11_25 : certs11_25.length = 100 := by decide +kernel

theorem jensen11_range25 {n : ℕ} (h1 : 5287 ≤ n) (h2 : n < 5387) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_25 5287 chunk11_25 (n - 5287) (by rw [len11_25]; omega)
  rw [show 5287 + (n - 5287) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_26 : checkAll 275 tab11 11 5387 certs11_26 = true := by decide +kernel

theorem len11_26 : certs11_26.length = 100 := by decide +kernel

theorem jensen11_range26 {n : ℕ} (h1 : 5387 ≤ n) (h2 : n < 5487) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_26 5387 chunk11_26 (n - 5387) (by rw [len11_26]; omega)
  rw [show 5387 + (n - 5387) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_27 : checkAll 275 tab11 11 5487 certs11_27 = true := by decide +kernel

theorem len11_27 : certs11_27.length = 100 := by decide +kernel

theorem jensen11_range27 {n : ℕ} (h1 : 5487 ≤ n) (h2 : n < 5587) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_27 5487 chunk11_27 (n - 5487) (by rw [len11_27]; omega)
  rw [show 5487 + (n - 5487) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_28 : checkAll 275 tab11 11 5587 certs11_28 = true := by decide +kernel

theorem len11_28 : certs11_28.length = 100 := by decide +kernel

theorem jensen11_range28 {n : ℕ} (h1 : 5587 ≤ n) (h2 : n < 5687) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_28 5587 chunk11_28 (n - 5587) (by rw [len11_28]; omega)
  rw [show 5587 + (n - 5587) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_29 : checkAll 275 tab11 11 5687 certs11_29 = true := by decide +kernel

theorem len11_29 : certs11_29.length = 100 := by decide +kernel

theorem jensen11_range29 {n : ℕ} (h1 : 5687 ≤ n) (h2 : n < 5787) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_29 5687 chunk11_29 (n - 5687) (by rw [len11_29]; omega)
  rw [show 5687 + (n - 5687) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem chunk11_30 : checkAll 275 tab11 11 5787 certs11_30 = true := by decide +kernel

theorem len11_30 : certs11_30.length = 13 := by decide +kernel

theorem jensen11_range30 {n : ℕ} (h1 : 5787 ≤ n) (h2 : n < 5800) : Hyperbolic (jensen 11 n) := by
  have := checkAll_spec certs11_30 5787 chunk11_30 (n - 5787) (by rw [len11_30]; omega)
  rw [show 5787 + (n - 5787) = n by omega] at this
  exact hyp11_of_check (by omega) _ this

theorem jensen11_finite {n : ℕ} (h1 : 2787 ≤ n) (h2 : n ≤ 5799) : Hyperbolic (jensen 11 n) := by
  rcases Nat.lt_or_ge n 2887 with c0 | c0
  · exact jensen11_range0 (by omega) c0
  rcases Nat.lt_or_ge n 2987 with c1 | c1
  · exact jensen11_range1 (by omega) c1
  rcases Nat.lt_or_ge n 3087 with c2 | c2
  · exact jensen11_range2 (by omega) c2
  rcases Nat.lt_or_ge n 3187 with c3 | c3
  · exact jensen11_range3 (by omega) c3
  rcases Nat.lt_or_ge n 3287 with c4 | c4
  · exact jensen11_range4 (by omega) c4
  rcases Nat.lt_or_ge n 3387 with c5 | c5
  · exact jensen11_range5 (by omega) c5
  rcases Nat.lt_or_ge n 3487 with c6 | c6
  · exact jensen11_range6 (by omega) c6
  rcases Nat.lt_or_ge n 3587 with c7 | c7
  · exact jensen11_range7 (by omega) c7
  rcases Nat.lt_or_ge n 3687 with c8 | c8
  · exact jensen11_range8 (by omega) c8
  rcases Nat.lt_or_ge n 3787 with c9 | c9
  · exact jensen11_range9 (by omega) c9
  rcases Nat.lt_or_ge n 3887 with c10 | c10
  · exact jensen11_range10 (by omega) c10
  rcases Nat.lt_or_ge n 3987 with c11 | c11
  · exact jensen11_range11 (by omega) c11
  rcases Nat.lt_or_ge n 4087 with c12 | c12
  · exact jensen11_range12 (by omega) c12
  rcases Nat.lt_or_ge n 4187 with c13 | c13
  · exact jensen11_range13 (by omega) c13
  rcases Nat.lt_or_ge n 4287 with c14 | c14
  · exact jensen11_range14 (by omega) c14
  rcases Nat.lt_or_ge n 4387 with c15 | c15
  · exact jensen11_range15 (by omega) c15
  rcases Nat.lt_or_ge n 4487 with c16 | c16
  · exact jensen11_range16 (by omega) c16
  rcases Nat.lt_or_ge n 4587 with c17 | c17
  · exact jensen11_range17 (by omega) c17
  rcases Nat.lt_or_ge n 4687 with c18 | c18
  · exact jensen11_range18 (by omega) c18
  rcases Nat.lt_or_ge n 4787 with c19 | c19
  · exact jensen11_range19 (by omega) c19
  rcases Nat.lt_or_ge n 4887 with c20 | c20
  · exact jensen11_range20 (by omega) c20
  rcases Nat.lt_or_ge n 4987 with c21 | c21
  · exact jensen11_range21 (by omega) c21
  rcases Nat.lt_or_ge n 5087 with c22 | c22
  · exact jensen11_range22 (by omega) c22
  rcases Nat.lt_or_ge n 5187 with c23 | c23
  · exact jensen11_range23 (by omega) c23
  rcases Nat.lt_or_ge n 5287 with c24 | c24
  · exact jensen11_range24 (by omega) c24
  rcases Nat.lt_or_ge n 5387 with c25 | c25
  · exact jensen11_range25 (by omega) c25
  rcases Nat.lt_or_ge n 5487 with c26 | c26
  · exact jensen11_range26 (by omega) c26
  rcases Nat.lt_or_ge n 5587 with c27 | c27
  · exact jensen11_range27 (by omega) c27
  rcases Nat.lt_or_ge n 5687 with c28 | c28
  · exact jensen11_range28 (by omega) c28
  rcases Nat.lt_or_ge n 5787 with c29 | c29
  · exact jensen11_range29 (by omega) c29
  exact jensen11_range30 (by omega) (by omega)

theorem jensen11_fails : ¬ Hyperbolic (jensen 11 2786) := by
  have h : lagOK 275 tab11 11 2786 lagPt11.1 lagPt11.2 = true := by decide +kernel
  rw [← tab11_spec.1] at h
  exact not_hyperbolic_of_lagOK (by norm_num) tab11_spec.2 (by norm_num) (by norm_num) _ _ h

/-- **Jensen threshold `N(11) = 2787`**, conditional only on the named tail hypothesis `JensenTail 11 5800`. -/
theorem jensen11_threshold (htail : JensenTail 11 5800) :
    (∀ n, 2787 ≤ n → Hyperbolic (jensen 11 n)) ∧ ¬ Hyperbolic (jensen 11 2786) := by
  refine ⟨fun n hn => ?_, jensen11_fails⟩
  rcases Nat.lt_or_ge n 5800 with h | h
  · exact jensen11_finite hn (by omega)
  · exact htail n h

end JensenThreshold
