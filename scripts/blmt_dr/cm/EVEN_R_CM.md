# d_ℓ(r) for even r: the obstruction is a θ-twisted CM form (BLMT conjecture fails: proved for r = 2 at every ℓ ≡ 3 mod 4; numerical for r = 4, 6, 10)

2026-11-15. Research draft, not refereed. Lean: only the witnesses (r,ℓ) = (2,19), (4,17) are formalized (`RamanujanTau/BLMT/Main.lean`); the general statements below are not. Tags: **[P]** proved here (modulo the cited standard
facts), **[C]** cites a standard theorem, **[N]** numerical, **[G]** gap. Conventions exactly as `../dlr.py`
(D f = U(Φ^r f), X = D∘U, k = ((r+2)/2)(ℓ−1), S_odd = largest X-bijective subspace of S̄_k,
d_ℓ(r) = min{t : X^t D(M̄_{ℓ−1}) ⊆ S_odd}). Companion: `../oddr/ODD_R_PROOF.md` (odd r, other agent).

## 0. Results

* **Theorem 1 (r = 2) [P].** d_ℓ(2) = 0 for every prime ℓ ≡ 1 (mod 4), ℓ ≥ 13, and d_ℓ(2) ≥ 1 for every
  prime ℓ ≡ 3 (mod 4), ℓ ≥ 7. So BLMT's conjecture "d_ℓ(r) = 0 for ℓ ≥ r+5" is false for r = 2 at
  infinitely many primes (all primes inert in ℚ(i)), and true at the split ones. [N] d_ℓ(2) = 1 exactly for
  ℓ ≡ 3 (4), ℓ ≤ 103.
* **Mechanism [P].** Let s ≡ rℓ (mod 24), 0 ≤ s < 24, κ = ℓ−1−r/2. Then D(M̄_{ℓ−1}) ⊆ Q := Δ^{t}S̄_{k'}
  = η^{rℓ}·S̄_κ(ν_η^{−s}) (t = ⌊rℓ/24⌋, k' = κ+s/2), and on Q, X ≅ U_{ℓ²} on S̄_κ(ν_η^{−s}).
  A U_ℓ-killed form there is, after θ^{r/2+2}, a form of weight **r/2+4** with multiplier ν_η^{−s}
  (supersingular companion / Jochnowitz θ-cycle). So the obstruction lives in the ℓ-independent-weight
  **target space T_r(ℓ) := S_{r/2+4}(SL₂ℤ, ν_η^{−rℓ})**, and the nil vectors of D(M̄) are exactly
  ν = η^{rℓ}·θ^{ℓ−3−r/2} T̄ with T ∈ T_r(ℓ) non-ordinary at ℓ.
* **Conjecture A (even r) [N].** For even r and prime ℓ ≥ r+5:
  d_ℓ(r) ∈ {0,1}, and d_ℓ(r) = 1 ⟺ U_{ℓ²} (≡ T_{ℓ²} mod ℓ) is singular mod ℓ on T_r(ℓ).
  Verified against the direct computation of d for all r ≤ 16 even (ℓ ≤ 61, r = 2,4 to ℓ ≤ 103) with no
  exception (`predict.py` vs `dlr.py`/`ranks.py`). The "≤" direction (T_r-invertible ⇒ d = 0) is [P] when
  also T'_r := S_{r/2+4}(ν_η^{−r}) has U_{ℓ²} invertible (e.g. T'_r = 0, which holds for r ∈ {2,4,6,10}).
  The "≥" direction needs D(M̄_{ℓ−1}) = Q, which holds in every computed case ([N], `ranks.py`: rank D = dim Q
  for all r ≤ 16, ℓ ≤ 61) and is proved for r = 2 by Theorem 1's argument.

### Table of target spaces (a = 24−s; T_r(ℓ) = η^{a}·M_{(r+s)/2−8}(SL₂ℤ))

| r | ℓ mod 24 class | T_r(ℓ) | CM? | consequence |
|---|---|---|---|---|
| 2 | ℓ≡1,5 (12) | 0 | – | d = 0 [P] |
| 2 | ℓ≡7 (12) | ⟨η^{10}⟩ | ℚ(i) | d ≥ 1 [P] |
| 2 | ℓ≡11 (12) | ⟨η²E₄⟩ | ℚ(i) | d ≥ 1 [P] |
| 4 | ℓ≡1 (3) | 0 | – | d = 0 [P] |
| 4 | ℓ≡2 (3) | ⟨η⁴E₄⟩ | ℚ(√−3) | d = 1 at every ℓ≡2 (3) [N, ≤103] |
| 6 | ℓ≡1 (4) | 0 | – | d = 0 [P] |
| 6 | ℓ≡3 (4) | ⟨η⁶E₄⟩ | ℚ(i) | d = 1 at every ℓ≡3 (4) [N] |
| 10 | ℓ≡1 (4) | 0 | – | d = 0 [P] |
| 10 | ℓ≡7 (12) | ⟨η²E₄²⟩ | ℚ(i) | d = 1 [N] |
| 10 | ℓ≡11 (12) | ⟨η^{10}E₄⟩ | ℚ(i) | d = 1 [N] |
| 8 | ℓ≡1 (3) | ⟨η^{16}⟩ | no | sporadic: ℓ=13 (boundary ℓ=r+5) |
| 8 | ℓ≡2 (3) | ⟨η⁸E₄⟩ | no | sporadic (none ≤ 61) |
| 12 | all | ⟨η^{12}E₄⟩ | no | none ≤ 61 |
| 14 | ℓ≡1 (12) | ⟨η^{10}E₆⟩ | no | **ℓ = 61** (61 ∣ a₆₁) |
| 14 | ℓ≡7 (12) | ⟨η^{22}⟩ | no | ℓ = 19 (boundary) |
| 14 | ℓ≡5 (12) / 11 (12) | ⟨η²E₄E₆⟩ / ⟨η^{14}E₄⟩ | no | none ≤ 61 |
| 16 | ℓ≡1 (3) / 2 (3) | ⟨η^{16}E₈⟩ / ⟨η⁸E₄⟩ | no | none ≤ 61 |

CM tests: `cmcheck.py` (coefficients vanish off norms of ℚ(i) / ℚ(√−3)). This answers the r = 8, 14 puzzle:
the target weight is r/2+4, not r/2. The lacunary η^8, η^{14} themselves never enter; the targets η⁸E₄, η^{16},
η^{10}E₆, η^{22}, … are non-CM, so failures are sporadic (non-ordinary primes of a fixed non-CM form), and the
two "boundary" failures (8,13), (14,19) are the case ℓ = r+5 where κ = r/2+4, i.e. T_r(ℓ) = S̄_κ itself.
Infinite families occur exactly when T_r(ℓ) contains a CM form whose field has ℓ inert: these are products
η^a·E₄^i (Serre/Clader–Kemper–Wage-type lacunary η-products): η^{10}, η²E₄, η⁴E₄, η⁶E₄, η²E₄², η^{10}E₄.

Verified obstruction vectors [N] (`hvsT.py`): the nilpotent component of D(M̄_{ℓ−1}) is
ν = c·η^{rℓ}·θ^{ℓ−3−r/2}T̄ with T as in the table, for (r,ℓ) = (2,19),(2,23),(4,17),(4,23),(6,19),(6,23),
(10,19),(10,23) (several hundred nonzero coefficients each).

## 1. General lemmas (any even r, ℓ ≥ r+5)

Notation: for t ∈ ℤ/24, S̄_w(ν^t) = mod-ℓ cusp forms with multiplier ν_η^t = η^{t₀}·M̄(SL₂ℤ) (t₀ ≡ t, 0 ≤ t₀ < 24),
filtration w(η^{t₀}g) := t₀/2 + w(g). U_ℓ, V_ℓ, θ = q d/dq act on q^{1/24}-series.

**(F1) [C/P].** For G with multiplier: w(θG) ≤ w(G)+ℓ+1, with equality iff ℓ ∤ w(G).
*Proof.* θ(η^{t₀}g) = η^{t₀}(ϑg + ((w+t₀/2)/12)E₂g), ϑ the Serre derivative, E₂ ≡ E_{ℓ+1}; then Serre's
argument (E_{ℓ+1} and A = E_{ℓ−1} have no common zero) applies verbatim.

**(F2) [C].** w(f|U) ≤ ℓ + (w(f)−1)/ℓ (level 1); BLMT Lemma 3.x: ω(f) ≤ k ⇒ ω(f|U) ≤ ℓ−1.

**θ-cycles [P].** If G ≠ 0 and U G ≡ 0 then θ^{ℓ−1}G = G, and in the cycle G, θG, …, θ^{ℓ−2}G the filtration
rises by ℓ+1 except at drops after members with ℓ | w; with drop sizes s_j(ℓ−1): Σ s_j = ℓ+1, and there are
exactly one drop (s = ℓ+1, post-drop value ≡ 2 mod ℓ) or two drops (s₁+s₂ = ℓ+1, 2 ≤ s_j ≤ ℓ−1, post-drop
value ≡ 1+s_j mod ℓ, followed by ℓ−1−s_j rises). (Counting steps: Σ(1+ i_j) = ℓ−1 with i_j ≡ −1−s_j.)

**Lemma T [P].** If G is U-killed with w(G) = κ, 3 ≤ κ ≤ ℓ−1, then w(θ^{ℓ+1−κ}G) = ℓ+3−κ.
*Proof.* The predecessor θ^{ℓ−2}G cannot have filtration κ−ℓ−1 < 0, so G is post-drop; κ ≡ 1+s gives
s = κ−1 (one-drop would need κ = 2). Hence two drops, the other s' = ℓ+2−κ. Rise ℓ−κ times to ℓ(ℓ+1−κ),
then drop s': ℓ(ℓ+1−κ)+ℓ+1−(ℓ+2−κ)(ℓ−1) = ℓ+3−κ.

**Lemma 1 (S_odd ⊆ D(S̄_{ℓ−1})) [P].** S_odd = X(S_odd) ⊆ D(U(S̄_k)) and U(S̄_k) ⊆ S̄_{ℓ−1} by (F2) (constant
term preserved). Consequences: r_ℓ(r) ≤ dim S_odd ≤ dim S_{ℓ−1}; and
**d_ℓ(r) = 0 ⇒ ∃ f ∈ M̄_{ℓ−1} with f(∞) = 1 and D f ≡ 0** (take D(E_{ℓ−1}) = D(g), g cuspidal, f = E_{ℓ−1}−g).
Equivalently: if every f ∈ ker D is cuspidal, then d_ℓ(r) ≥ 1. (Also: d ≥ 1 ⟺ rank D(M̄) > dim S_odd.)

**Lemma 2 (image and dictionary) [P].** Write s, t = (rℓ−s)/24, k' = κ + s/2, 𝒮 := S̄_κ(ν^{−s}).
(i) D(M̄_{ℓ−1}) ⊆ Q := Δ^{t}S̄_{k'} = η^{rℓ}𝒮 (mod ℓ η^{rℓ} ≡ η(ℓz)^r). [ord_∞ D f ≥ ⌈rδ/ℓ⌉ = t+1 for s > 0,
and w(D f) ≤ k by BLMT Lemma 3(b).] dim Q = dim S_k − ⌊r(ℓ²−1)/(24ℓ)⌋, BLMT's R_ℓ(r)
(**note**: `ranks_r1to16.log` used ⌊(k−1)/12⌋ when k ≡ 2 (12); the correct dim S_k is ⌊k/12⌋−1 there).
(ii) X(η(ℓz)^r h) = η(ℓz)^r U_{ℓ²}h exactly (Φ^rη^r = η(ℓ²z)^r and U(V(A)B) = A·U(B)); and
U(η(ℓz)^r h) = η^r U_ℓ h with U_ℓ h ∈ η^{−r}S̄_{ℓ−1} ⊆ S̄_κ(ν^{−r}) (class −r = −sℓ).
(iii) Hence if U_{ℓ²} is invertible on 𝒮 then Q ⊆ S_odd and d_ℓ(r) = 0.

**Lemma 3 (where U_{ℓ²}-kernels go) [P].** If U_{ℓ²} is singular on 𝒮, there is 0 ≠ G, U_ℓG = 0, with either
G ∈ 𝒮 or G ∈ U_ℓ(𝒮) ⊆ S̄_κ(ν^{−r}); w(G) = κ (the next weight down, κ−(ℓ−1), is negative), and by Lemma T
θ^{r/2+2}G is a nonzero U-killed element of S̄_{r/2+4}(ν^{−s}) = T̄_r(ℓ), resp. S̄_{r/2+4}(ν^{−r}) = T̄'_r.
So: **T̄_r(ℓ) = T̄'_r = 0 (or U_{ℓ²} invertible on both) ⇒ d_ℓ(r) = 0.** For r ∈ {2,4,6,10}, T'_r =
η^{24−r}M_{r−8} = 0 and T_r(ℓ) = 0 exactly at the split primes listed in the table. This proves the "d = 0"
rows. (Conversely a non-ordinary T ∈ T_r(ℓ), weight 2 ≤ r/2+4 ≤ ℓ−1, gives G = θ^{ℓ−3−r/2}T̄ ∈ 𝒮 with
U_ℓG = 0, i.e. Q ⊄ S_odd; this is the vector ν above.)

## 2. Proof of Theorem 1, d_ℓ(2) ≥ 1 for ℓ ≡ 3 (mod 4) [P]

Fix ℓ ≡ 3 (4), ℓ ≥ 7, δ = (ℓ²−1)/24. Suppose d_ℓ(2) = 0. By Lemma 1 there is f ∈ M̄_{ℓ−1}, f(∞) = 1, with
U(fΔ^{2δ}) ≡ 0. Since Δ^{2δ} = η^{2ℓ−2}·V(η^{2ℓ−2}) mod ℓ, this says F♮ := f·η^{2ℓ−2} is U-killed.

**Step 1 (θ-cycle of F♮).** F♮ has multiplier ν^{2ℓ−2}, leading exponent (ℓ−1)/12 (coefficient 1), and
w(F♮) ∈ {ℓ−1, 2ℓ−2} (w(f) ∈ {0, ℓ−1}). Since (2ℓ−2)/24 ≢ 0 in 𝔽_ℓ, every cycle member keeps this exact
leading exponent, so is η^{2ℓ−2}·(level-1 form with nonzero constant term): its filtration is ≥ ℓ−1 and
≠ ℓ+1 (M̄₂ = 0).
* w(F♮) = ℓ−1: F♮ is post-drop (predecessor would be < 0), s = ℓ−2, other s = 3; θF♮ has filtration 2ℓ,
  θ²F♮ has 2ℓ+ℓ+1−3(ℓ−1) = 4 < ℓ−1. Contradiction.
* w(F♮) = 2ℓ−2: predecessor would be ℓ−3 < ℓ−1, so F♮ is post-drop with s = ℓ−3, other s = 4; θF♮: 3ℓ−1,
  θ²F♮: 4ℓ, θ³F♮: ℓ+5. So θ³F♮ = η^{2ℓ−2}·g₀ with g₀ ∈ M̄₆, g₀(∞) = (−1/12)³ ≠ 0, i.e.
  θ³F♮ = c·E₆η^{2ℓ−2}, c ≠ 0, and it is U-killed.
Hence **U(E₆η^{2ℓ−2}) ≡ 0**, equivalently (η^{2ℓ−2} ≡ V(η²)η^{−2}) **U_ℓ(E₆/η²) ≡ 0 mod ℓ**.

**Step 2 (a mock-modular identity).** Let F := E₆/η² = q^{−1/12}+… ∈ M^!_5(ν^{−2}), coefficients c_F(n) at
q^{n/24}. Let h_ℓ be the unique form in M^!_{−3}(ν^{−2ℓ}) with h_ℓ = q^{−2ℓ/24} + O(q^{1/24}); it is
η^{−2ℓ}P_ℓ with P_ℓ ∈ M_{ℓ−3}(SL₂ℤ) ∩ ℤ[[q]] (unique, integral by echelon). Then for ℓ ≡ 3 (mod 4):

  **c_F(ℓn) = −(n/2)⁴ · c_{h_ℓ}(n)   for all n with ℓ ∤ n.**

*Proof [P modulo standard harmonic Maass form theory, C: Bruinier–Funke 2004; Bringmann–Ono; Hecke
operators for η-multipliers].* Let M ∈ H_{−3}(ν^{−2}) be the Maass–Poincaré series with principal part
12⁴q^{−1/12}. Since M^!_{−3}(ν^{−2}) has no form with that principal part (η^{−2}M_{−2} = 0), ξ_{−3}M is a nonzero
multiple of the unique cusp form η²E₄ ∈ S₅(ν²) (CM by ℚ(i)), and D⁴M = D⁴M⁺ ∈ M^!_5(ν^{−2}) has principal
part q^{−1/12}, so F = D⁴M⁺ (that space is ⟨E₆/η²⟩), i.e. a⁺(m) = c_F(m)/(m/24)⁴, a⁺(−2) = 12⁴. Now T_ℓ maps ν^{2} to ν^{2ℓ} and
S₅(ν^{2ℓ}) = η^{14}M_{−2} or η^{22}M_{−6} = 0 for ℓ ≡ 7, 11 (12); so ξ(M|T_ℓ) ∝ (ξM)|T_ℓ = 0 and M|T_ℓ =
U_ℓM⁺ + χℓ^{−4}V_ℓM⁺ is weakly holomorphic with principal part χℓ^{−4}a⁺(−2)q^{−2ℓ/24}, hence equals
χℓ^{−4}12⁴h_ℓ. Reading coefficients at ℓ ∤ n: (ℓn/24)⁻⁴c_F(ℓn) = a⁺(ℓn) = χℓ^{−4}12⁴c_{h_ℓ}(n) gives the identity
(χ = −1 numerically). **[N]** The identity is checked in exact integer arithmetic for ℓ = 7, 11, 19, 23, 31,
43 (`mockid.py`, ratio exactly −1, no exceptions).

(The CM input is exactly "T_ℓ kills the shadow": a_ℓ(η²E₄) = 0 at inert ℓ, here even forced by the multiplier.)

**Step 3 (non-vanishing).** If c_F(ℓn) ≡ 0 for all n, then c_{h_ℓ}(n) ≡ 0 for all ℓ ∤ n ((n/2)⁴ is a unit).
Then P_ℓ = h_ℓη^{2ℓ} ≡ h_ℓ·V(η²) has only exponents divisible by ℓ, so θP̄_ℓ = 0. But P̄_ℓ ≠ 0 lies in M̄_{ℓ−3},
its filtration is ℓ−3 (the only nonnegative weight ≤ ℓ−3 in its class mod ℓ−1), ℓ ∤ ℓ−3, so by (F1)
w(θP̄_ℓ) = 2ℓ−2 and θP̄_ℓ ≠ 0. Contradiction. Hence U_ℓ(E₆/η²) ≢ 0, contradicting Step 1; so d_ℓ(2) ≥ 1. ∎

**[N] cross-check:** `e6test.py`: U_ℓ(E₆η^{2ℓ−2}) ≡ 0 mod ℓ **iff** ℓ ≡ 1 (mod 4), all 11 ≤ ℓ ≤ 400
(Sturm-complete test). (For ℓ ≡ 1 (4) this is consistent: there the kernel element f with f(∞) ≠ 0 exists,
forced by dim M_{ℓ−1} = dim Q + 1.)

**Remarks.** (a) For r = 2: dim S_{ℓ−1} = ⌊(ℓ−1)/12⌋ = a and dim Q = a + [ℓ ≡ 3 (4)], so at inert ℓ BLMT's
rank bound R_ℓ(2) is never attained (r_ℓ(2) ≤ R_ℓ(2) − 1) [P, Lemma 1]. (b) d ≤ 1 (i.e. d = 1) is [N] only:
it would follow from "dim Q_nil = 1", i.e. the kernel vector θ^{ℓ−4}T̄ ∉ U_{ℓ²}(𝒮); ker U_{ℓ²}|𝒮 has dim ≤ 1
by Lemma 3 [P]. (c) Steps 1–3 should extend to r = 4, 6, 10 (F = E_?/η^r with shadow the CM form in T'…);
not done. (d) The proof never needs D(M̄) = Q.

## 3. BLMT's remark (ℓ ≤ 29, r_ℓ(r) = 1 ⇒ d_ℓ(r) = 0)

See `rl.py` output in the report: pairs with ℓ ≤ 29, ℓ ≥ r+5, r_ℓ(r) = 1 and d = 1.

## 4. Files

`probe.py` (Fitting decomposition, nil components), `survey.py`, `heck.py`, `look.py` (CM support tests),
`thetacmp.py`, `combfit.py`, `hvsT.py` (identify ν = η^{rℓ}θ^{ℓ−3−r/2}T), `ranks.py` (+ logs: rank D,
dim S_odd, dim Q, d), `kerD.py`, `kerDcm.py`, `predict.py` (Conjecture A test; logs `predict_*.log`),
`cmcheck.py` (CM test of η^aE₄^iE₆^j), `e6test.py`, `mockid.py` (Step 2 identity), `rl.py` (r_ℓ(r)).

## 5. CORRECTION after targeted runs (supersedes Conjecture A as stated in §0)

Direct d (ranks_targeted.log): (22,41) d=1, (22,43) 0, (26,31) 1, (26,37) 0, (26,43) 1, (26,47) 1, (24,53) 0,
(24,59) 1, **(20,101) d=0** although U_{ℓ²} is singular on T_20(101) = ⟨η^{20}E₄⟩. So Conjecture A ("U_{ℓ²}
singular on T_r(ℓ)") is FALSE at (20,101). The U_ℓ-kernel variant (`predict2.py`, `predict2_220.log`) misses
(22,41). Resolution: also track T'_r = S_{r/2+4}(ν_η^{−r}) (the class reached by U_ℓ):

| (r,ℓ) | U_ℓ-kernel in T_r(ℓ) | U_ℓ-kernel in T'_r | d |
|---|---|---|---|
| (2,19) | 1 | – (T'=0) | 1 |
| (24,59) | 1 | 1 | 1 |
| (22,41) | 0 | 1 | 1 |
| (20,101) | 0 | 1 | 0 |
| (22,43) | 0 | 0 | 0 |

Revised statement: (a) [P] no U_{ℓ²}-kernel in T_r(ℓ) or T'_r ⇒ d = 0; (b) [N, all data] U_ℓ-kernel in T_r(ℓ)
⇒ d = 1; (c) T'_r-only kernels are undetermined by the target data: the U-killed class −r form must lie in
U_ℓ(𝒮) (equivalently U_{ℓ²} singular on 𝒮 = S_κ(ν^{−s})), which is the exact criterion d≥1 ⟺ dim Q_nil ≥ 1 (given
D(M̄)=Q, true in all data). For r ∈ {2,4,6,10} T'_r = 0 so (a)+(b) decide everything.
r_ℓ(r) (rl.py): =1 with d=1 for (2,19),(2,23),(4,17),(4,23),(6,19),(6,23),(10,19),(10,23) — these contradict
BLMT's remark; r_ℓ=0, d=1 for (2,7),(2,11),(4,11),(6,11),(8,13),(14,19),(9,29).
