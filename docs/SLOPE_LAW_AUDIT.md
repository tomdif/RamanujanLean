# Audit of the s = −1 slope law (BL_SHARPNESS_PROOF.md §4.10)

Date: 2026-11-17. This is an adversarial referee read by one AI instance (not a human expert). It covers
§4.10 line by line, with §4.5–4.9 for context. `BL_SHARPNESS_PROOF.md` was not edited.

**Theorem under audit.** Let ℓ ≥ 5 be regular (T_ℓ invertible mod ℓ on M_κ(SL₂(ℤ)) for every
κ ≤ ℓ+1). Let k ≥ 4 and k′ ≥ 2 be even with k + k′ = ℓ+1, let 1 ≤ j ≤ k′−1, and put
w = k + 2j − (ℓ−1). Then U on tame-level-1 overconvergent forms of weight w has dim S_k + dim M_{k′}
slopes equal to j. The residual characteristic polynomial of that segment is that of u·T_ℓ on S_k
together with u·T_ℓ⁻¹ on M_{k′}, where u = ∏_{i<j}(−1−i)/(k+i).

## Overall verdict

**I found no mathematical error that breaks the argument.** I checked Steps 0–8 against the sources
I could obtain: Katz 1973 (Thm 2.5.1, Lemma 2.6.1, Props 2.6.2 and 2.8.1, Thm 3.10.7) and Coleman 1996
(Thm 5.4, Cor 5.4.1, Prop 6.6, Thm 6.1 with the small-level Remark, Prop 7.4). The theorem is proved
modulo standard cited results, subject to **one citation gap that needs a short routine argument**:

* **(G-Col)** Coleman states Cor 5.4.1 and Prop 7.4 only for X₁(N) with N ≥ 5. His small-level
  Remark (end of §6) extends only Theorem 6.1 to N < 5. The char-series factorization used in Step 8
  at tame level 1 is therefore not literally in the paper. The repair in §R2 below is standard
  (rerun Coleman at full level Γ(N) and take SL₂(ℤ/N)-invariants in characteristic 0), and is very
  likely written down somewhere in the later literature. I would call it routine, not a real hole.

The other findings are mis-citations, unnecessary hypotheses or loose sentences. None is load-bearing,
and each is repaired below:

* Step 0 cites "Γ₁(N) averaging". The correct source is Katz Prop. 2.8.1, which proves the level-1
  Katz expansion directly (level n = 3 or 4 and the GL₂(ℤ/n) projector, of order prime to p ≥ 5).
* The c′ window is wider than claimed. With the integrality rounding that Step 3 already uses, every
  Step-3 inequality holds for **1/2 < c′ < ℓ/(ℓ+1)**. So the sentence "which is what forces
  c′ > (ℓ−1)/(ℓ+1)" is false, though harmless (exact computation in §N1).
* Step 8: the k = 4 caveat in "Descent" is unnecessary. The w ≤ 2 vertex induction never uses Step 4 at
  (k−2, j+1), because the finite block A′ is literally the same matrix in both lattices (§R4).
* Two items are used but not stated: the j = 0 case of Steps 3–5 (the ordinary part at weights 2−k′
  and 0, which feeds both endpoints), and the k = 2 kernel correction to Coleman's Cor 5.4.1. Both are
  supplied in §R3 and §R5.
* D1 is an immediate corollary of D4 (same right-hand side). `SlopeCounts.lean` compiles standalone
  (checked today: `lake env lean`, exit 0, no errors or sorries), but it is still not imported by the build.

Scope is unchanged from the draft: level 1, s = −1, regular ℓ, j ≤ k′−1. Nothing here bears on
level 6, half-integral weight, ε, G4 or G5.

**Unverified items.**
* The Jochnowitz/Katz filtration rule was not re-read from the source. It is standard: Katz,
  *A result on modular forms in characteristic p* (LNM 601, 1977), which gives w(θf) ≤ w(f)+ℓ+1 with
  equality iff ℓ ∤ w(f), for ℓ ≥ 5 and level 1.
* Coleman's paper was read from a `pdftotext` extraction with damaged mathematical symbols. The
  statements quoted below are my reading of that text.

---

## Per-step verdicts

| Step | Content | Verdict |
|---|---|---|
| 0 | Katz norms, level 1 | **sound; citation repaired** (Katz 2.8.1, not Γ₁(N) averaging; sup-norm remark added, §R1) |
| 1 | Lemma H incl. row 0 | **sound** (each inequality re-derived; Katz–Lubin input matches Katz 3.10.7) |
| 2 | decay of R | **sound** |
| 3 | lattice inequalities | **sound**; window for c′ is actually (1/2, ℓ/(ℓ+1)); justification of the lower end is wrong but harmless (§N1) |
| 4 | vertex ⟺ A′ invertible | **sound** (Hodge-type lower bound makes the touching point a vertex; spelled out §R6) |
| 5 | contraction, decomposition, R_j | **sound** (both fixed-point maps are ℓ-contractions; mod-π formulas check) |
| 6 | recursion | **sound** (identity re-derived; D_K y ≡ θy; tails killed; the lattice maps under ∂_K and ·R check, §N1) |
| 7 | D1–D4 | **sound**; D1 ⟸ D4 trivially; D3 base-case interpolation argument valid (degree claim checked); re-verified directly to ℓ < 260 |
| 8 | induction, Coleman/Bol, endpoints, descent | **sound modulo (G-Col)**; k = 4 caveat unnecessary; j = 0 ordinary input and the k = 2 kernel made explicit (§R3–R5) |

---

## Step-by-step notes

### Step 0
Katz, Thm 2.5.1 / Lemma 2.6.1 / Prop 2.6.2 (level n ≥ 3, p ∤ n, weight k ≥ 2 or k = 0) gives the
expansion Σ r^a b_a / E_{p−1}^a with b_a in a chosen complement B(n,k,a). It is an isomorphism onto
r-overconvergent integral sections. Lemma 2.6.1 uses Igusa: E_{p−1} has simple zeros mod p.
**§2.8, Prop 2.8.1 does level 1 for p ≠ 2, 3.** Take n = 3 or 4, choose the section of (2.6.1.1)
GL₂(ℤ/n)-invariant, and apply the projector P = (1/#GL₂)Σg; #GL₂(ℤ/3) = 48 and #GL₂(ℤ/4) = 96 are
prime to p. Level-1 forms are the invariants. This is exactly Step 0. "Γ₁(N) averaging" is the wrong
description: Γ₁(N) is not normal, as §4.10 itself notes. See §R1 for the sup-norm half of the claim.

### Step 1 (Lemma H)
Each piece re-derived:
* **Canonical quotient.** Katz Thm 3.10.7 (Lubin): for ord(a) < p/(p+1) the canonical subgroup exists
  and its nonzero points have ordinal (1−ord a)/(p−1); for ord(a) < 1/(p+1), ord(a′) = p·ord(a) on E/H.
  So Φ: circle ρ → circle ℓρ has degree ℓ and |Φ*t| = |t|_{ℓρ} on the source circle.
* **Residue formula.** The trace of differentials along a finite étale map of annuli preserves
  residues. So a_n = Res(Φ*(t^{−n})η), and |Tr η|_{ℓρ} ≤ |η|_ρ in the dlog norm. ✓
* **Normalization.** Tr(f dq/q) = (Uf) dq/q, checked on the Tate curve: Φ*q = q^ℓ, and the 1/ℓ from
  dq/q = ℓ⁻¹dQ/Q cancels the trace multiplicity. ✓
* **|Vη²|_ρ = ℓ^ρ.** Write Vf(E,ω) = f(E/H, (φ^∨)*ω). Then [ℓ] = φ^∨∘φ and v(φ′(0)) = 1−σ give
  v((φ^∨)′(0)) = σ = v(E). So |VΔ/Δ^ℓ| = ℓ^{12σ}, and Δ is a unit on supersingular discs. ✓
  This also confirms |A²|_ρ = |E|_ρ, the "A² lifts Hasse" input.
* **Assembling the bound.** |Uf|_{ℓρ} ≤ |f|_ρ ℓ^{(ℓ+1−w)ρ} on supersingular circles. Converting with
  |E^{−s}| makes s cancel. On the ordinary Shilov point the bound is ≤ 1, by q-integrality. Step 0 at
  radius ℓρ, then ρ → 1/(ℓ+1), gives v(M_{tr}) ≥ min(tℓ, ℓ(t−1)+a−1−r)/(ℓ+1). ✓
* **Rounding.** It is legitimate because M_{tr} ∈ ℤ_ℓ: the x_r are defined over ℤ_ℓ.
* **Elliptic points.** Working at Katz level n = 3/4 makes E = t·unit on every supersingular disc.
  Sup norms are invariant under the finite étale pullback.
* **Row 0.** The row-0 correction is right, and harmless: rows t < j only need v ≥ t.

### Step 2
The identity 12(ℓ−1)R·dlog q = dlog(Δ/VΔ) re-derives. A unit on an annulus is c·t^m(1+h) with
|h| < 1 circle by circle, and t·d/dt does not increase circle norms. So the dlog norm is ≤ 1 and
|R|_ρ ≤ ℓ^ρ. Note ℓ ∤ 12(ℓ−1). The class-2 Katz expansion is allowed: k = 2 ≥ 2 in Katz 2.5.1.
At level 1, b₀ ∈ M₂ = 0, so ρ₀ = 0. ✓

### Step 3
Every bullet was re-derived by hand and then checked by exact rational arithmetic (`audit_arith.py`,
§N1) for all 5 ≤ ℓ < 70, all even k ≥ 4, all 0 ≤ j ≤ k′−1, and rows and columns up to J+40. Using the
rounded bound v(M_tr) ≥ max(0, ⌈min(tℓ, ℓ(t−1)+a−1−r)/(ℓ+1)⌉), the set of admissible c′ is
**exactly the open interval (1/2, ℓ/(ℓ+1))**, uniformly in (k, j). The finite computation reports
an upper end above ℓ/(ℓ+1); that is a truncation artifact, since the tail-row bound needs
c′ ≤ ℓ/(ℓ+1) as t → ∞, and column decay needs strict inequality.

The doc's claim that the low-row tail margin "forces c′ > (ℓ−1)/(ℓ+1)" ignores rounding. At n = 1,
μ(t, J+1) = t − (t+ℓ−j)/(ℓ+1) ∈ (t−1, t), so ⌈μ⌉ = t, and the scaled entry is ≥ t + c′ > t for any
c′ > 0. The binding constraint is row j at n = 2 (and low rows at n ≥ 2): 2c′ > 1. The stated window
lies inside the true one, so nothing downstream changes.

### Step 4
A principal d-minor other than the low block has a row with bound ≥ j replacing a row with bound ≤ j−1.
The row bounds are integers, so every such term has valuation ≥ H+1. Hence c_d ≡ ±ℓ^H det A′ mod ℓ^{H+1}. ✓
The step from "v(c_d) = H" to "the NP has a vertex at (d, H)" also needs the Hodge-type lower bound
NP ≥ h (every principal i-minor has valuation ≥ the sum of the i smallest row bounds). The draft
omits it; see §R6.

### Step 5
Both fixed-point equations were re-derived:
* G = A′⁻¹(ℓ^jΔ⁻¹G(C′G+D′) − B′).
* G′ = ℓ^j(C′+D′G′)(A′+B′G′)⁻¹Δ⁻¹, where right multiplication by ℓ^jΔ⁻¹ scales column t by ℓ^{j−t}.

Both are |ℓ|-Lipschitz on bounded integral matrices. The infinite products converge because the
columns of U lie in 𝓛, so they tend to 0. The B′ tail columns tend to 0 because c′ > 1/(ℓ+1).

N ≡ D′ − C′A′⁻¹B′ mod π. Rows t > j and tail rows of [C′ D′] vanish mod π, and the tail columns of
D′ and B′ vanish mod π. So R_j is block upper-triangular, with zero lower diagonal block, and
det(1−XN) mod π = det(1−X R_jj). ✓

A cleaner consequence, used in §R4: given V(w,j), the slope-j multiplicity equals the number of
nonzero eigenvalues of R̄_jj. **V(w,j+1) is not needed for the count.**

### Step 6
* **Identity.** U D_K = ℓ∂_K U − ℓK·U·R re-derives, using Uθ = ℓθU, U(a·Vb) = b·Ua and P = P* + ℓVP. ✓
* **Lattice maps.** ∂_K x_r = [∂b_r·E + (s−r)b_r·∂E]·E^{s−r−1} is an integral combination of indices
  ≤ r+1. So ∂_K maps 𝓛(a−2, j−1) into 𝓛(a, j), using λ_w(r+1) = λ_K(r).
  * Note: the Serre derivative ∂_K preserves overconvergence while θ does not
    (Coleman–Gouvêa–Jochnowitz). The proof correctly uses only ∂_K and multiplication by R, never θ,
    on overconvergent forms. θ appears only on q-series mod π.
* **Multiplication by R.** It maps 𝓛(a−2, j−1) into 𝓛(a, j) because
  max(r+u−J, 0) ≤ max(r−J+1, 0) + max(u−1, 0). Checked in §N1. ✓
* **Projection.** The projection p commutes with U, so N·p·D_K y = p·∂_K y′ − ℓK·N·p(Ry) exactly. ✓
* **Tails.** Equal q-series mod π ⇒ equal non-tail coordinates mod π. This holds because the b̄_r with
  r ≤ J are linearly independent mod ℓ, via the q-expansion principle and E ≡ 1, and because tail terms
  are ≡ 0 mod π as q-series. Then "R_j kills tails" finishes it. ✓
* **Low coordinates.** The low coordinates of y and y′ (≡ G·x̃ mod π) contribute θ(F̄il^{j−2}(K)) ⊂
  F̄il^{j−1}(w) and ∂_K(F̄il^{j−2}) ⊂ F̄il^{j−1}(w), so they vanish in the quotient. ✓
* **Constant.** c_j = (W₀−K)/W₀ with W₀ ≡ k+j−1 and K ≡ k+2j−1 mod ℓ, so c_j = −j/(k+j−1). ✓

### Step 7
* **D1.** For a = k+2j, both sides of D4 read dim S_k + dim M_{k′}, so D1 is D4 twice. The
  θ-isomorphism follows from the filtration rule: a nonzero class in gr^{j−1}(K) has filtration exactly W₀
  with ℓ ∤ W₀, so w(θz) = W₀+ℓ+1, which is not ≤ W₀+2.
* **D3 base.** The "polynomial on each class" claim is right. Summation by parts writes
  Σ t·gr^t as (w−2)·dim M_{a+(w−2)(ℓ−1)} − Σ_{t ≤ w−3} dim M_{a+t(ℓ−1)}. Each term is
  (κ − r(κ mod 12))/12 + c(κ mod 12), with κ mod 12 determined by (ℓ, w, t) mod 12 and the t-period
  dividing 6. So the left side is a polynomial of degree ≤ (1, 2) in (ℓ, w) on each class. The right side
  is ((w−2)/2)·dim S^new_w(Γ₀(ℓ)), polynomial on classes for w ≥ 4.
* **Interpolation.** `rc_vertex_base.py` uses all admissible ℓ < 400 and all even 4 ≤ w < 200 per
  class, a full tensor grid, so the interpolation is valid.
* **Lean.** `gr_one` states dim S_k as `dimM k − 1`, which is wrong at k = 2. The Lean theorem has no
  k ≥ 4 hypothesis, but it is still a true statement about `dimM`, since it compiles. It should only be
  *read* as dim S_k for k ≥ 4, which is the range used.

### Step 8
Logic re-traced in full; see §R4 for the clean form of the induction. Checks:
* **w ≤ 2 vertices.** j−1 ≤ k̃′−1 for k̃ = k+2 ⟺ 2j ≤ k′ (for k′ ≥ 4). ✓
* **V(w,1).** The (0,0) block is T̄_ℓ on M̄_{k+2}, since rows t ≥ 1 of U·x₀ vanish mod π. Regularity
  applies because k+2 ≤ ℓ+1. ✓
* **w > 2 vertices.** Coleman Prop 7.4 gives det(1−Ver·T | H(k−2)) = det(1−U_p·T | M_k(N;p)) /
  det(1−U_p·T | E_k(N;p)_{k−1}). At level 1 the numerator is M_w(Γ₀(ℓ)). Its U-eigenvalues are α, β
  for each level-1 eigenform (Eisenstein: 1 and ℓ^{w−1}) and ±ℓ^{(w−2)/2} on newforms. Removing the
  one critical Eisenstein series leaves exactly the draft's list: dim M_w zeros, dim S_w^new at
  (w−2)/2, dim S_w at w−1. ✓
* **Coleman's Note 2.** The removed critical Eisenstein series is θ^{w−1} of the weight-(2−w) p-adic
  Eisenstein series, consistent with the list.
* **Bol transfer.** j″ = j−w+1 = ℓ−k−j, and a″ = k+2j″. ✓
* **No slope strictly between j−1 and j.** All classical slopes are integers since w is even, and the
  θ-part has a vertex. So (d, H) is a vertex. ✓
* **Endpoint k′ ≥ 4.** No other slope equals w−1: θ-part slopes j″ ≥ 1 shift to ≥ w, and the classical
  slopes are < w−1. The multiplicity dim S_{k′} + dim M_k matches D2. The Eisenstein residuals are
  1 + ℓ^{k−1} ≡ 1 and 1/(1 + ℓ^{k′−1}) ≡ 1, so M_k ⊕ S_{k′} and S_k ⊕ M_{k′} give the same
  characteristic polynomial. ✓
* **Endpoint k′ = 2.** The count is right; see §R5 for the Coleman k = 2 correction.
  dim S₂(Γ₀(ℓ)) + 1 = dim M_{ℓ+1} was checked for all 2,260 primes 5 ≤ ℓ < 20000 (§N2).
* **Descent.** chain_product ∏_{i=2}^{k′−1} c_i = −k and bol_product u_{k′−1} = 1 both check, by hand
  via (k−1)!(ℓ−k)! ≡ (−1)^k, and numerically for every even k at all primes ℓ < 3000. Their Lean
  forms are in the built `SlopeRecursion.olean`. ✓

---

## Repairs

### R1. Step 0, written out
Fix n ∈ {3, 4} and G = GL₂(ℤ/n), of order 48 or 96, prime to ℓ ≥ 5.

By Katz Prop 2.8.1, for each weight a ≥ 2 and each r ∈ O with v(r) = ρ, the map
Σ_t r^t b_t / E^t ↦ section is an isomorphism from {(b_t) : b_t ∈ B(1, a, t) ⊗ O, b_t → 0} onto
integral sections S(O, r, 1, a). Here B(1, a, t) = B(n, a, t)^G is a complement of
E·M_{a+(t−1)(ℓ−1)} in M_{a+t(ℓ−1)}, both over ℤ_ℓ.

S(O, r, n, a) is the ring of sections over the formal scheme 𝔛_r = Spf(Sym ω^{−(ℓ−1)} / (E·Y − r))^∧.
Its special fiber is {Y·Ē = 0}. Ē has simple zeros (Igusa), so the special fiber is reduced, and 𝔛_r is
normal; locally it is O⟨t, Y⟩/(tY − r) near a supersingular point. Hence the integral sections are
exactly the sections of sup norm ≤ 1 on the generic fiber X_ρ(n).

Taking G-invariants and passing through the finite étale quotient X_ρ(n) → X_ρ(1), which preserves sup
norms, gives ‖Σ c_t b_t E^{−t}‖_{X_ρ} = max_t |c_t|·ℓ^{tρ}. (This uses that a basis of B(1, a, t)
stays a basis mod ℓ.) Weight w = a + s(ℓ−1) is handled by the factor E^s, as in the draft.

### R2. Coleman at tame level 1 (G-Col)
Coleman §§2–7 use only these features of X₁(N), N ≥ 5:
* a smooth proper fine moduli curve over W(F̄_p) with ordinary locus cut out by E_{p−1}, which has
  simple zeros;
* ω, the Gauss–Manin bundle H_k, and Kodaira–Spencer;
* the Frobenius lift via the canonical subgroup;
* the classical comparison through Eichler–Shimura and the Eisenstein count of Lemma 6.7.

All of these hold verbatim for X(N), N ≥ 3, over W[ζ_N]. The finite group G = SL₂(ℤ/N) acts on X(N)
by automorphisms. These commute with U (since ℓ ∤ N), with θ^{k−1}, which on q-expansions is G-equivariant
by Bol's identity, with Ver, and with all the maps of Thm 5.4 and Prop 6.6.

In characteristic 0 the idempotent e = |G|⁻¹Σg exists (|G| need not be prime to ℓ here), and taking
e-parts is exact. Hence:
* Cor 5.4.1 holds for e·M^†, that is, for level-1 overconvergent forms in Katz's sense, by R1 and
  Coleman's Remark that small-level M^† is compatible with Katz.
* Prop 7.4 holds with M_k(N;p)^G = M_k(Γ₀(ℓ)) and E_k(N;p)^G = span(E_k^{ord}, E_k^{crit}).

The characteristic series of U on e·M^† divides that on M^†(Γ(N)). The quotient M_k^†/θ^{k−1}M_{2−k}^†
is a direct summand compatibly with the exact sequence, so the factorization restricts.

The effort is that of a careful paragraph, not a new idea. A reader may prefer to cite a later source
that states Coleman's theorem at level Γ₀(N) for all N prime to p; I did not locate one in this audit.

### R3. The j = 0 input (ordinary part)
Both endpoints use the ordinary part at an s = −1 weight:
* weight 2−k′, class k (endpoint k′ ≥ 4);
* weight 0, class ℓ−1 (endpoint k′ = 2).

They need its multiplicity to be dim M_{class}, with residual T̄_ℓ. This is Steps 3–5 at j = 0. There
Λ^{≥0} = 𝓛 and N = U. Step 3 at j = 0 (rows t ≥ 1 and the row-0 tail have scaled valuation > 0) is
included in the exact check of §N1, and holds for every k ≥ 4. So Ū lands in F̄il⁰ = M̄_{class} and
kills tails. Its (0,0) block is the q-series operator Ū = T̄_ℓ on M̄_{class}, since T_ℓ ≡ U mod ℓ in
weight ≥ 2. By regularity it is invertible. Hida theory gives the same thing; this proof avoids citing
Hida at negative weight, which §4.10's "still to pin down" list worried about.

### R4. The induction, stated without the k = 4 caveat
For fixed ℓ, induct on k downward from ℓ−1. The statement S(k) is: for every 1 ≤ j ≤ k′−1,
* V(w_j, j) holds, meaning A′_j is invertible mod π in the lattice (k, j); and
* R̄_jj (the gr^j → gr^j block of R_j) is invertible with the stated characteristic polynomial.

S(k) gives the theorem at (k, j): by Step 5, the number of slopes equal to j is the number of nonzero
eigenvalues of R̄_jj, which is dim gr^j = dim S_k + dim M_{k′} by D4. V(w_j, j+1) is not needed.

Proof of S(k), assuming S(k̃) for all k̃ > k:
1. **V(w_j, j) for a = k+2j ≤ ℓ+1.** Let 𝒜 be the finite matrix (U restricted to rows and columns of
   index < j), with row t divided by ℓ^t. 𝒜 is the same matrix in every lattice (k̃, ·) with
   J̃ ≥ j−1, because no tail index occurs. By block Schur, det 𝒜 ≡ ∏_{t<j} det R̄^{(k_t)}_{tt}(w)
   mod π, where k_t = a−2t. The t = 0 factor is det T̄_ℓ|M̄_a. Each t ≥ 1 factor is the theorem at
   (k_t, t), with k_t ≥ k+2 and t ≤ k_t′−1 (because a ≤ ℓ+1); it is nonzero by S(k_t). So no use of
   Step 4 at k−2 is needed, and k = 4 is not special.
2. **V(w_j, j) for a > ℓ+1.** Apply Step 4 in the lattice (k, j″) at weight 2−w to turn item 1 into an
   NP vertex. Transfer it by Coleman (R2) and D3 to an NP vertex at (w, j), and convert back by Step 4
   in the lattice (k, j). Step 4 needs only k ≥ 3, plus the lower bound R6.
3. **Chain and endpoint.** As in the draft: Step 6, D1, and the endpoint at w = k′ via Coleman and D2,
   or via R5 when k′ = 2.
4. **Descent.** Divide by ∏ c_i, using chain_product and bol_product.

### R5. Coleman's Cor 5.4.1 at k = 2
At k = 2 the map θ: M₀^† → M₂^† has kernel the constants, whose U-eigenvalue is 1. So the
characteristic series of U on θM₀^† is P(0, ℓT)/(1 − ℓT), not P(0, ℓT). Taken literally, Cor 5.4.1 at
k = 2 would put a spurious eigenvalue ℓ in weight 2. (Coleman's surrounding Lemmas 5.3 and 6.7 treat
k = 0 separately.)

The draft's k′ = 2 endpoint already divides out the constant ("θ on M₀^† kills the constant 1"), so it is
correct. I record this so that nobody "fixes" it back. With the level-1 Prop 7.4 at k = 2, H(0) has
U-characteristic polynomial det(1 − U·T | M₂(Γ₀(ℓ))), with all slopes 0 and dimension g₀(ℓ)+1. That is
dim M_{ℓ+1} (§N2), consistent with V(2,1).

### R6. Step 4, lower bound written out
Order the basis by row bound β(t) (t for t < j, j otherwise; the true bounds are ≥ these). Every
principal i-minor is a sum of products of i entries from i distinct rows, so its valuation is at least
h(i), the sum of the i smallest β's. h is convex with a corner at d, with slopes ≤ j−1 to the left and
≥ j to the right, and NP ≥ h.

If v(c_d) = H = h(d), then NP(d) ≤ v(c_d) = h(d) ≤ NP(d). Convexity then forces left slope ≤ j−1 and
right slope ≥ j at d. Conversely, a vertex of NP at (d, H) forces v(c_d) = H. So V(w,j) ⟺ "exactly d
slopes ≤ j−1, summing to H".

---

## New numerical evidence

All Python ran niced and single-threaded, with peak memory well under 1 GB. Scripts:
`/private/tmp/claude-501/-Users-thomasdifiore/1baa43e0-9643-458b-8681-0a73f9f4e386/scratchpad/audit_arith.py`
(exact arithmetic), and the repo's `rc_chain_sweep.py` (actual U-matrices).

**N1. Step 3 and the Step 6 lattice maps (exact).** For every prime 5 ≤ ℓ < 70, every even k ≥ 4
with k′ ≥ 2, every 0 ≤ j ≤ k′−1, rows and columns ≤ J+40:
* the set of c′ satisfying all Step-3 inequalities is (1/2, ℓ/(ℓ+1)), up to the truncation artifact at
  the top end;
* the set is never empty;
* the doc's window ((ℓ−1)/(ℓ+1), ℓ/(ℓ+1)) is always inside it.

Results:
* **Step 3 window.** 5,688 (ℓ, k, j) cases, including j = 0. Lower end 1/2 for every ℓ.
* **Step 6 lattice maps.** ∂_K raises the index by ≤ 1, and multiplication by R uses
  v(ρ_u) ≥ ℓ(u−1)/(ℓ+1). Both map 𝓛(a−2, j−1) into 𝓛(a, j) in all 16,296 (ℓ, k, j, c′) cases, with
  c′ ∈ {1/2+1/100, (2ℓ−1)/(2ℓ+2), ℓ/(ℓ+1) − 1/(8ℓ+8)}. **0 failures.**

**N2. Dimension identities (direct counts, no interpolation).** Results are in the table below.

| check | range | outcome |
|---|---|---|
| D1–D4, direct | all primes 5 ≤ ℓ < 260 | D1 252,986 · D2 3,087 · D3 126,493 · D4 256,073 cases, **0 failures** (draft: ℓ < 400 via `rc_vertex_counts.py`; this is an independent reimplementation) |
| dim S₂(Γ₀(ℓ)) + 1 = dim M_{ℓ+1} (k′ = 2 endpoint and V(2,1)) | 2,260 primes < 20000 | no failures |
| u_{k′−1} ≡ 1 (bol_product), every even k | all primes 5 ≤ ℓ < 3000 | no failures |
| `SlopeCounts.lean` (D1, D2, D4) | standalone `lake env lean` | compiles, exit 0, no errors or sorries, 80 s, 3.7 GB RSS |

**N3. Actual matrices at new primes (`rc_chain_sweep.py`).** The draft's matrix evidence reached
ℓ ≤ 23. This audit ran ℓ = 29 for even k = 4, …, 16 and every j ≤ 11 that 63-bit precision allows
(PR = min(j+5, 12), and PR must be ≥ j+1). The run was stopped at k = 16 to keep machine load low, and
ℓ = 31 was not reached. Each case checks, on the
truncated U-matrix at c′ = ℓ/(ℓ+1) (the draft's convention):
* the vertex;
* every Step-3 block bound, including tails;
* the recursion on all of F̄il^{J−1}, tails included;
* the control constant c_j + 1;
* the characteristic polynomial of R_j|gr^j against the law.

Results at ℓ = 29:
* **67 (k, j) cases**, weights from −22 up to w > 2. In every case the vertex holds and every Step-3
  block bound holds, tails included.
* **Law:** the characteristic polynomial of R_j|gr^j equals the law in **67/67**.
* **Recursion:** holds in **1,260/1,260** tests (1,176 non-trivial).
* **Control:** the wrong constant c_j + 1 passes **0**.
* **Skipped for precision:** 54 high-j cases.
* **Failures:** none.

This is new matrix-level confirmation at a prime beyond the draft's ℓ ≤ 23.

Not run: ℓ = 31 and 37 matrices, and k ≥ 18 at ℓ = 29, held back to stay light while four Lean jobs were running (load average
≈ 21). Precision limits mean high j at ℓ ≥ 29 needs multiprecision (`fmpz_mod`) rewrites of
`rc_tail_lattice.py`.

---

## What remains, precisely

1. **(G-Col)** Write R2 out with references to Coleman's numbered statements, or find a published
   statement of Cor 5.4.1 and Prop 7.4 at tame level 1. Difficulty: low.
2. **Filtration rule.** Cite Katz 1977 precisely, after reading it.
3. **Section edits.** Fold R1, R3, R4, R5, R6 and the corrected c′ window into §4.10.
4. **Lean.** Wire `SlopeCounts.lean` into the build.

None of these is a mathematical gap in the sense of a missing idea. The argument does not touch the open
items G4 and G5 or the transfer to level 6 and half-integral weight; those remain as listed in §4.10
"Scope".

## Sources read
* Coleman, *Classical and overconvergent modular forms*, Invent. Math. 124 (1996):
  [wstein.org PDF](https://wstein.org/people/coleman/papers/classical_and_overconvergent_forms.pdf).
  Read: §2 hypotheses (p > 3, N > 4), Thm 5.4, Cor 5.4.1, Lemma 5.3, Prop 6.6, Lemma 6.7,
  Thm 6.1 with its small-level Remark, Note 2, Prop 7.4.
* Katz, *p-adic properties of modular schemes and modular forms*, LNM 350 (1973):
  [scan](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/katz73.pdf).
  Read: Thm 2.5.1, Lemma 2.6.1, Prop 2.6.2, §2.8 / Prop 2.8.1, Thm 3.10.7.
