# Literature check: the s = −1 slope law (BL_SHARPNESS_PROOF.md §4.5–4.10)

Date: 2026-11-17. Sources were read as arXiv PDFs or HTML full text. Quotations
are copied from `pdftotext` output or from the LaTeX `alttext` of the arXiv HTML,
and the math has been re-typed; nothing is quoted from memory. Not a human
expert review.

**Statement under test (§4.10).** ℓ ≥ 5 regular. k ≥ 4 and k′ ≥ 2 are even with
k + k′ = ℓ+1, 1 ≤ j ≤ k′−1, and w = k + 2j − (ℓ−1). Then U_ℓ on overconvergent forms
of tame level 1 and weight w has exactly dim S_k + dim M_{k′} slopes equal to j.
The residual characteristic polynomial of that segment is that of u·T_ℓ on S_k
together with u·T_ℓ⁻¹ on M_{k′}, where u = ∏_{i<j}(−1−i)/(k+i). The general §4.6
form is w = k + 2j + s(ℓ−1) with u = C(s,j)/C(k+j−1,j).

**Translation used throughout.** A classical weight w′ = k + 2j + s(ℓ−1) has
r = w′ − 2. If k + 2j ≤ ℓ+1, then r ≡ k + 2j − 2 (mod ℓ−1). The residue class
"a, b or s" of the Galois papers is therefore k + 2j − 2, and r − (that class) =
s(ℓ−1) ≡ −s (mod ℓ). Note that k + 2j ≤ ℓ+1 ⟺ 2j ≤ k′ ⟺ w ≤ 2 at s = −1.

---

## Q1. Slope multiplicities: **partially known**

They are predicted by the Bergdall–Pollack ghost conjecture and proved
component by component in the generic case by Liu–Truong–Xiao–Zhao. No source
states the closed-form count.

* **Bergdall–Pollack, arXiv:1607.04658 / 1611.03804**, Conjecture 1.3: "If p is
  an odd Γ₀(N)-regular prime or p = 2 and N = 1, then NP(G_κ) = NP(P_κ) for each
  κ ∈ W." This covers every p-adic weight, so it includes w ≤ 0. They also say
  that Buzzard's algorithm "exploits … their interaction with Coleman's
  θ-operator, to recursively predict classical U_p-slopes". Fact 1.4 records
  numerical agreement of Buzzard's algorithm with the ghost slopes at classical
  weights.
* **Liu–Truong–Xiao–Zhao, arXiv:2302.07697v4**, Theorem 1.3 (Ghost conjecture):
  "Assume p ≥ 11 and that r̄ : Gal_Q → GL₂(F) is an absolutely irreducible
  representation such that r̄_p is reducible and very generic (i.e.
  2 ≤ a ≤ p−5). Then for every w_⋆ ∈ m_{C_p}, the Newton polygon
  NP(C_r̄(w_⋆,−)) is the same as the Newton polygon NP(G_σ(w_⋆,−)), stretched in
  both x- and y-directions by m(r̄) times, except possibly for the their slope
  zero parts." Remark 1.4(3) adds: "In [Bu05], Buzzard proposed an algorithm to
  predict slopes … under the Buzzard-regular condition … its proof in a recent
  work of Eunsu Hur [Hu24+]."
* **Hur, arXiv:2508.02761**, Theorem 1.1 (r̄-Slope theorem). For p ≥ 11 and
  r̄ as in LTXZ with a ∈ {2,…,p−5}, "for all k ≡ a+2b+2 mod p−1, the sequence
  given by v_r̄^{(ε)}(k) equals the sequence of slopes of the space of modular
  forms S_k(Γ₀(N))_r̄". This covers classical weights and classical slopes only.
* **Wang, arXiv:2609.16714** (très ramifié local ghost theorem). It covers the
  a = 0 très ramifié type. This type does not occur at level 1 for regular ℓ,
  where every residual form is ordinary.
* **Small primes and special weights.** Buzzard–Calegari (p = 2, weight 0),
  Buzzard–Kilford (p = 2, v₂(w_κ) < 3), Roe (p = 3), Kilford (p = 5, conductor
  25) and Kilford–McMurdy (p = 7, conductor 49) are listed in BP Theorem 1.5. Each
  is p ≤ 7 with either boundary or character weights, or p = 2. BP Prop. 3.6 gives
  weight-0 ghost slopes for p = 3, 5, which "agree with those conjectured in
  Loeffler's paper [20, Conjecture 3.1]". For p = 7, Remark 3.7 gives the i-th
  ghost slope i + 2v₇((2i)!/⌊(i−1)/2⌋!) − v₇(i) − [14∣i]. At ℓ = 7 and w = 0
  (k = 4, j = 1) this gives a single slope 1, which agrees with
  dim S₄ + dim M₄ = 1, but it is a ghost prediction. Jacobs' p = 3 work
  (p = 3 < 5) was not re-read.

**How our statement differs.**
1. LTXZ give the slopes as the Newton polygon of a ghost series per component.
   No paper extracts "exactly dim S_k + dim M_{k′} slopes equal to j at weight
   k + 2j − (ℓ−1)". Deriving it from LTXZ would be a combinatorial exercise on
   ghost series. Our §4.10 reviewer's independent ghost implementation matched
   in 28,349 cases, but that implementation is unchecked against BP.
2. LTXZ do not cover the following:
   * the Eisenstein part, where global r̄ is reducible;
   * components with a ∉ [2, p−5]; in the usual normalization a ≡ (weight − 2)
     for an ordinary component of that weight, so the S_{ℓ−1} component (a = p−3)
     is excluded;
   * ℓ = 5 and ℓ = 7, since LTXZ need p ≥ 11;
   * the slope-0 part when r̄_p is split.
   Our statement is proved by a different method (Katz lattice, θ-recursion,
   Coleman), covers the whole level-1 space for every regular ℓ ≥ 5, and does
   not use the p-adic local Langlands correspondence.

---

## Q2. Residual characteristic polynomials / reductions at slope j: **known on the Galois side for 2j ≤ k′; not found as a U_ℓ statement at s = −1, and not found for k′/2 < j**

* **j = 1. Bhattacharya–Ghate–Rozensztajn, arXiv:1504.03838**, Theorem 1.1:
  "Let p > 3, let k ≥ 2p+2 and let r = k−2 ≡ b mod (p−1), with 2 ≤ b ≤ p. Suppose
  that the slope v(a_p) = 1. Then V̄^{ss}_{k,a_p} is as follows: … 3 ≤ b ≤ p−1 ⟹
  μ_λ·ω^b ⊕ μ_{λ⁻¹}·ω, if p ∤ r−b, with λ = (b/(b−r))·(a_p/p) ∈ F̄_p^×;
  ind(ω₂^{b+1}), if p ∣ r−b." Their introduction adds: "As far as we know, the
  shape of the reduction is not known for all weights, for any other (positive)
  integral slope." With b = k and b − r ≡ s this gives a_p/p ≡ (s/k)·λ, which is
  u for j = 1.
* **All integral slopes j ≤ (p−3)/2 on non-subtle components. Arsovski, "On the
  reductions of certain two-dimensional crystalline representations, II",
  arXiv:1808.03224v3 (Feb 2021).** This is the decisive prior result. Notation:
  ν = ⌊v_p(a)⌋ + 1; s ∈ {1,…,p−1} with s ≡ k−2 mod (p−1); k is "non-subtle" iff
  k ≢ 3, 4, …, 2ν+1 mod p−1. Definitions:
  `Red_{s,ν}(l,λ) = μ_λ ω^{s+l−ν+2} ⊕ μ_{λ⁻¹} ω^{ν−l−1}`, and
  `R^{s,ν}_0 = D_s \ ∪_{i∈{0,…,ν−2}, j>0} R^{s,ν}_{i,j}`, where R^{s,ν}_{i,j} is
  the annulus j ≤ v_p(t − b_i) < j+1 around b_i = s + i(p−1) + 2.
  > **Theorem 2.** … Suppose that k is "non-subtle" … If v_p(a) = ν−1 ∈ Z_{>0} then
  > V̄_{k,a} ≅ Red_{s,ν}(0, λ_{k,ν}) if k ∈ R^{s,ν}_0; Red_{s,ν}(j, λ_{k,ν,i,j}) if
  > k ∈ R^{s,ν}_{i,j} and i+j < ν−1; Irr(b_i) if k ∈ R^{s,ν}_{i,j} and i+j ≥ ν−1, where
  > `λ_{k,ν} = \binom{s−ν+2}{ν−1} a / ( \binom{s−k+2}{ν−1} p^{ν−1} ) ∈ F̄_p^×`.

  "This result is known for ν = 2 by the work of Bhattacharya, Ghate, and
  Rozensztajn." The proofs assume k > p^100, which is reduced to via Berger's
  local constancy (Part I, §5). Throughout, ν ≤ (p−1)/2.

  *Translation.* Take ν = j+1 and s_A = k+2j−2. Then
  \binom{s_A−ν+2}{ν−1} = C(k+j−1, j). Also s_A − w′ + 2 = −s(ℓ−1) ≡ s (mod ℓ), so
  \binom{s_A−w′+2}{j} ≡ C(s, j). Hence **a/ℓ^j ≡ λ · C(s,j)/C(k+j−1,j) = λ·u**,
  and Red(0,λ) = ω^j ⊗ (μ_λ ω^{k−1} ⊕ μ_{λ⁻¹}). That is ρ̄_g ⊗ ω^j for an ordinary
  g of weight k with a_ℓ(g) = λ. The companion term fits the same shape with
  λ = α⁻¹, up to the homological/cohomological convention. The region condition
  k ∈ R₀ means s ≢ 0, 1, …, j−1 (mod ℓ), that is C(s,j) ≢ 0. This is our
  "u = 0 for 0 ≤ s < j" observation (§4.6). The non-subtle condition is
  s_A ≥ 2j+2, i.e. k ≥ 4, provided k + 2j ≤ ℓ+1, i.e. **2j ≤ k′**. For 2j > k′,
  s_A = 2j − k′ is subtle. Arsovski III (arXiv:2102.13568) treats subtle
  components only for non-integral slopes: "Theorem 2. If k ∈ 2Z and
  v_p(a) ∈ (0,(p−1)/2) \ Z then Θ̄_{k,a} is irreducible."
* **j = 2. Ghate–Majumder, arXiv:2610.19293 (Oct 2026)**, Theorem 1.1, "Case
  5 ≤ a ≤ p−1: μ_λ·ω^{a−1} ⊕ μ_{λ⁻¹}·ω², if p ∤ (r−a)(r−a+1), with
  λ = ((a−1)(a−2)/((r−a)(r−a+1)))·(a_p/p²)" (k ≥ 3p+4, a ≠ 4). With a = k+2 this
  is C(k+1,2)/C(s,2), which is u for j = 2. It agrees with Arsovski at ν = 3,
  although this paper does not cite Arsovski II. It calls slope 2 "the important
  missing case", "a final test case before launching on a study of all integral
  slopes".
* **Related results.**
  * Ghate–Kumar, arXiv:1906.10364, Theorem 1.1: under k ≡ 2−κ mod p^{M+δ}, "there
    is an eigenform g … of slope α+κ−1 such that ρ̄_f ⊗ ω^{κ−1} ≃ ρ̄_g", with
    g ≡ θ^{κ−1} f. This is the qualitative θ-shift; it carries no constant.
  * Bergdall–Levin, arXiv:1908.09036: reduction constant for slope > ⌊(k−1)/p⌋.
    This is the region near the b_i, where C(s,j) = 0.
  * Bhattacharya–Ghate–Vangala, arXiv:2607.00930: fractional slopes only.
  * Nagel–Pande, Ghate–Rai, Bhattacharya–Ghate, Ganguli–Ghate: slopes in (1,3).
    These are non-integral, except slope 1 in BGR.

**How our statement differs.**
1. The Galois results are about classical crystalline representations at
   classical weights (s ≥ 0 and large). They give the shape of each slope-j
   eigenvalue but not the multiset: they do not say which g occur or how many
   slope-j forms there are. Our theorem is about U_ℓ at the non-classical weight
   s = −1, and it includes multiplicities.
2. A transfer is plausible but nowhere written. One would combine local
   constancy of the isolated slope-j factor of the Fredholm series (Coleman/Wan)
   with classical weights w′ ≡ w mod (ℓ−1)ℓ^N, where C(s′, j) ≡ C(−1, j), then
   apply Arsovski and the LTXZ multiplicities. That would recover the
   first-and-companion law for 2j ≤ k′, but only on LTXZ-covered components.
3. For **k′/2 < j ≤ k′−1** (w > 2, subtle classes, j ≥ 3) no integral-slope
   reduction formula was found anywhere.

---

## Q3. The constant u = C(s,j)/C(k+j−1,j) and the recursion: **constant known (Galois side); recursion and Rankin–Cohen derivation not found**

* The number u is exactly Arsovski's λ_{k,ν} factor (quoted above, 2018/2021).
  Its special cases are BGR (j = 1) and Ghate–Majumder (j = 2). There it is
  derived through the mod p and p-adic local Langlands correspondences and the
  combinatorics of Sym^r, not through modular forms.
* The ratio c_j = u_j/u_{j−1} = (s−j+1)/(k+j−1) follows trivially from the
  closed form, so the numbers are not new. Two things were not found anywhere:
  * the operator statement R_j = c_j·θ R_{j−1} θ⁻¹ on slope-j residual blocks of
    U_ℓ, proved with the Serre derivative and the identity
    U D_K = ℓ∂_K U − ℓK U R;
  * the Rankin–Cohen bracket heuristic.
  The searches covered "Rankin–Cohen + overconvergent + slopes", "theta operator
  + U_p + residual eigenvalue", Coleman θ, Pollack θ-cycles, and Buzzard's
  algorithm. The closest hits are Ghate–Kumar (θ, no constant), Buzzard's
  algorithm (θ used for slopes only), and Ghantous arXiv:2211.14111 (Rankin–Cohen
  brackets and overconvergent projection, unrelated to slopes).

---

## Q4. Application to partition congruences: **not found**

* Boylan–Webb, Trans. AMS 365 (2013), Theorem 1.2: "Let ℓ ≥ 5 be prime, and
  suppose that d_ℓ = 0. Then for all m ≥ 1, we have b_ℓ(m) ≤ 2m − 1." Remark
  (1): "The bound on b_ℓ(m) is sharp for all computed cases with ℓ ≥ 29." So
  sharpness is numerical only.
* Belmont–Lee–Musat–Trebat-Leder (Monatsh. Math. 173 (2014); arXiv:1510.01202),
  §5: "We conjecture that d_ℓ(r) = 0 for all ℓ ≥ r + 5."
* Searches found no proof of either statement, and no work that connects
  U_ℓ-slopes, ghost series or reductions of crystalline representations to
  b_ℓ(m) or d_ℓ(r). Bruinier–Ono's survey says only that one "can generically
  take b_ℓ(m) := 2m − 1".

---

## Closest known results

| Ours | Closest known | Difference |
|---|---|---|
| slope-j multiplicity dim S_k + dim M_{k′} at w = k+2j−(ℓ−1) | BP ghost conj. (conjecture); LTXZ Thm 1.3 (proved: p ≥ 11, abs. irreducible, very generic, away from slope 0) | closed form not stated; Eisenstein, a ∉ [2,p−5] and ℓ = 5, 7 not covered by LTXZ; different method |
| residual factor u·T_ℓ ⊕ u·T_ℓ⁻¹, u = C(s,j)/C(k+j−1,j) | Arsovski II Thm 2 (all j ≤ (p−3)/2, non-subtle, classical); BGR (j = 1); Ghate–Majumder (j = 2) | Galois side, classical weights, no multiplicities; ours is U_ℓ at s = −1. Subtle range 2j > k′ not covered anywhere |
| R_j = c_j θR_{j−1}θ⁻¹, Rankin–Cohen origin | Ghate–Kumar (θ shifts slope, ⊗ω, no constant) | not found |
| BW sharpness / BLMT d_ℓ(r) = 0 via slopes | BW 2013 and BLMT 2014 (numerics, conjecture) | not found |

## Bottom line on novelty

The constant is not new. Arsovski's 2021 Theorem 2 already gives, for every
integral slope j ≤ (p−3)/2 on non-subtle weight classes, reduction
ω^j ⊗ (μ_λ ω^{k−1} ⊕ μ_{λ⁻¹}) with a_p/p^j ≡ λ·C(s,j)/C(k+j−1,j). That is exactly
our u, and it includes the vanishing at s ∈ {0, …, j−1}. BGR (j = 1) and
Ghate–Majumder (j = 2, Oct 2026) are special cases, so any write-up must cite
them and present u as a re-derivation. The slope multiplicities are predicted by
the Bergdall–Pollack ghost conjecture and are, in principle, derivable from the
LTXZ ghost theorem on the components it covers, though no paper states the
closed-form count. What does appear new:

1. A self-contained proof on the overconvergent U_ℓ side. It works directly at
   the non-classical weight s = −1, gives multiplicity and residual polynomial
   (first term plus companion) together, and covers all of tame level 1,
   Eisenstein part included, for every regular ℓ ≥ 5. It uses Katz expansions,
   the canonical-subgroup trace bound, and a θ/Serre-derivative recursion
   instead of p-adic local Langlands.
2. The range k′/2 < j ≤ k′−1. These are weights w > 2 on subtle classes, where no
   integral-slope reduction formula is published.
3. The operator-level recursion R_j = c_j θR_{j−1}θ⁻¹ and its Rankin–Cohen
   reading.
4. The application to Boylan–Webb sharpness and the BLMT conjecture, where no
   prior use of slope theory was found.

Novelty is therefore in the method, the s = −1 and subtle ranges, and the
application. The formula for u is not new.

## Sources

[BP 1607.04658](https://arxiv.org/abs/1607.04658) ·
[BP II 1710.01572](https://arxiv.org/abs/1710.01572) ·
[BP oversight 2110.07973](https://arxiv.org/abs/2110.07973) ·
[LTXZ 2302.07697](https://arxiv.org/abs/2302.07697) ·
[Hur 2508.02761](https://arxiv.org/abs/2508.02761) ·
[Wang 2609.16714](https://arxiv.org/abs/2609.16714) ·
[BGR 1504.03838](https://arxiv.org/abs/1504.03838) ·
[Arsovski I 1711.03057](https://arxiv.org/abs/1711.03057) ·
[Arsovski II 1808.03224](https://arxiv.org/abs/1808.03224) ·
[Arsovski III 2102.13568](https://arxiv.org/abs/2102.13568) ·
[Ghate–Majumder 2610.19293](https://arxiv.org/abs/2610.19293) ·
[Ghate–Kumar 1906.10364](https://arxiv.org/abs/1906.10364) ·
[Bergdall–Levin 1908.09036](https://arxiv.org/abs/1908.09036) ·
[BGV 2607.00930](https://arxiv.org/abs/2607.00930) ·
[Ghate zig-zag 2211.12114](https://arxiv.org/abs/2211.12114) ·
[Ghantous 2211.14111](https://arxiv.org/abs/2211.14111) ·
[Boylan–Webb](https://people.math.sc.edu/boylan/reprints/partition.pdf) ·
[BLMT 1510.01202](https://arxiv.org/abs/1510.01202)
