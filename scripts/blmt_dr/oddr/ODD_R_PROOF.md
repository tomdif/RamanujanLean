# d_ℓ(r) for odd r: the Theorem A argument, its target, and the first counterexample

2026-11-15. Research draft, not reviewed by a human expert; the odd-r statements are not in Lean. Tags: **[P]** proved here,
**[C]** cites a published theorem, **[N]** numerical evidence, **[G]** gap.

Conventions as in `../dlr.py`: Φ = η(ℓ²z)/η(z), D_r f = U(Φ^r f), X_r = D_r∘U (apply U first; this
reproduces Boylan–Webb at r = 1), k = ((r+1)/2)(ℓ−1), S̄ = S_k ⊗ 𝔽_ℓ, S_odd = largest X̄-invertible
subspace of S̄, d_ℓ(r) = min{t : X̄^t D̄(M̄_{ℓ−1}) ⊆ S_odd} (BLMT (5.2)). BLMT conjecture d_ℓ(r) = 0
for all ℓ ≥ r+5. For odd r and odd ℓ, ℓ ≥ r+5 is the same as ℓ ≥ r+6.

## 0. Summary

Fix odd r and a prime ℓ ≥ r+6. Put

* s = rℓ mod 24 (odd, 1 ≤ s ≤ 23), λ = (ℓ−r−2)/2 ≥ 2, k′ = (ℓ−r−1+s)/2 (even),
  t_r = (rℓ−s)/24;
* 𝒮_r = S_{λ+1/2}(SL₂ℤ, ν_η^{−rℓ}) = η^{−s} S_{k′}(SL₂ℤ);
* V_r = Δ^{t_r} S̄_{k′} = η^{rℓ}𝒮_r ≡ η(ℓz)^r 𝒮_r (mod ℓ).

For r = 1 these are exactly BW's j, λ, k′, t, 𝒮, V.

| r = 1 object | odd r analogue |
|---|---|
| 𝒮 = S_{(ℓ−2)/2}(ν_η^{−ℓ}) | 𝒮_r = S_{(ℓ−r−1)/2}(ν_η^{−rℓ}) |
| Shimura image S^new_{ℓ−3}(Γ₀(6)), class (−(2/ℓ), −(3/ℓ)) | S^new_{ℓ−r−2}(Γ₀(N_r)), class C_r(ℓ) (§2) |
| weight ℓ−3 | weight ℓ−r−2 |
| θ⁴, target weight 6, (U₂,U₃) = (4, 9) | θ^{r+3}, target weight r+5, (U₂,U₃) = (u₂, u₃) (§3) |
| target class (−1,−1) at level 6, weight 6: empty | Yang class of η^{−r}S_{r+3}(SL₂ℤ): **empty iff S_{r+3}(SL₂ℤ) = 0, i.e. r ∈ {1,3,5,7,11}** |

Here N_r = 6 if 3 ∤ r and N_r = 2 if 3 | r.

**Theorem (odd r).** Let r ∈ {1, 3, 5, 7, 11} and ℓ ≥ r+6 prime (ℓ ≥ 13 if r = 1). Then d_ℓ(r) = 0.
Status: paper argument, conditional on cited inputs (see §5); not refereed. It cites Yang's correspondence, Theorem 1 for 3 ∤ r and the "(r,6) = 3" analogue for
r = 3. For 3 ∤ r the Lean `GeneralLift` already replaces Yang. The other steps are the r = 1 proof with
parameters changed.

**Counterexample.** For r = 9 and every r ≥ 13 below 24, the target class is non-empty. Its newform G_r gives
predicted failures at every prime ℓ ≥ r+6 with ℓ | a_ℓ(G_r). The first case is
**r = 9, ℓ = 29: d₂₉(9) = 1** (computed with `dlr.py`). The BLMT conjecture is therefore false for an odd r,
not only for the even r of the CM phenomenon.

## 1. The image of D̄ and the dictionary [P]

**Lemma 2_r.** For odd r and prime ℓ ≥ r+6, D̄(M̄_{ℓ−1}) ⊆ V_r.

*Proof.*
1. Let j = 0 if s ≥ r and j = ⌈(r−s)/24⌉ otherwise. Put a = s−r+24j ≥ 0 and c = (sℓ−r+24jℓ)/24.
   Since sℓ ≡ rℓ² ≡ r (mod 24), c is an integer.
2. Mod ℓ we have Φ^r ≡ Δ^{rδ}, with δ = (ℓ²−1)/24. One checks rδ = c + ℓe with e = t_r − j ≥ 0. Then
   U(V(A)B) = A·U(B) gives D̄f = Δ^{t_r−j}·U(Δ^c f).
3. The weight W = 12c+ℓ−1 of Δ^c f satisfies (W−1)/ℓ < s/2 + 12j + 1. So
   w(U(Δ^c f)) < ℓ + 1 + s/2 + 12j by (F2).
4. Its class mod ℓ−1 is that of κ = k′+12j, using s odd: 12c ≡ (ℓ−1)/2 + (s−r)/2 + 12j.
5. The next weight in the class is κ+ℓ−1 = ℓ + s/2 + 12j + (ℓ−r−3)/2 ≥ ℓ + s/2 + 12j + 3/2 because ℓ ≥ r+6.
   Hence w ≤ κ.
6. ord_q U(Δ^c f) ≥ ⌈c/ℓ⌉ = j+1, because 0 < sℓ−r < 24ℓ. So U(Δ^c f) = Δ^j g with g ∈ S̄_{k′}.
   Therefore D̄f = Δ^{t_r} g. ∎

The earlier "ℓ > 2r+4" obstruction came from applying the bound to M_k instead of M_{ℓ−1}. It is not needed.

**Dictionary.** For h ∈ 𝒮_r we have Ū(η(ℓz)^r h) = η^r U_ℓ h. Also Φ^r η^r = η(ℓ²z)^r exactly. Hence

  X̄(η(ℓz)^r h) = η(ℓz)^r U_{ℓ²} h.

The exponents of h lie in −s/24 + ℤ, and ℓ² ≡ 1 (mod 24). On h(24z), T_{ℓ²} = U_{ℓ²} + ε(·/ℓ)ℓ^{λ−1} + ℓ^{2λ−1}V_{ℓ²}.
So T_{ℓ²} ≡ U_{ℓ²} (mod ℓ) once λ ≥ 2, which is exactly ℓ ≥ r+6. The middle-term sign ε = (12/ℓ) was found
empirically: it is the sign for which the space is stable, and that was −1 at p = 5 and 7 in every case.

**Corollary.** If T_{ℓ²} is invertible mod ℓ on the integral lattice η^{−s}S_{k′}(ℤ), then V_r ⊆ S_odd,
and so d_ℓ(r) = 0 by Lemma 2_r. [P]

## 2. The Shimura class (answer to (1)) [C] + [N]

**For 3 ∤ r.** Yang, Nagoya Math. J. 215 (2014), Theorem 1 (arXiv 1110.1810), gives a Hecke isomorphism with
T_{p²} ↔ (12/p)T_p:

  S_{λ+1/2}(1, ν_η^{−s}) ≅ S^new_{2λ}(Γ₀(6))^{(w₂,w₃) = (−(8/s), −(12/s))}.

With s ≡ rℓ this is C_r(ℓ) = (−(2/r)(2/ℓ), −(12/r)(3/ℓ)).

**For 3 | r, s = 3m.** The space corresponds to S^new_{2λ}(Γ₀(2)) with w₂ = −(8/m), and T_{p²} ↔ (−4/p)T_p.
Here m ≡ (r/3)ℓ (mod 8), so C_r(ℓ) has w₂ = −(2/(r/3))(2/ℓ).
* Yang's abstract states "an analogous result for (r,6) = 3".
* **[G]** The exact theorem number and sign in that case were not checked against the paper. The class here is the numerical one.

**[N]** `yangclass.gp` (log `grid.log`) checks these classes for every odd s ≤ 23 and 2 ≤ λ ≤ 17 with nonzero space.
The test matches charpoly(T₂₅) and charpoly(T₄₉) on η^{−s}S_{k′} with the twisted a₅ and a₇ of newforms of levels 1, 2, 3 and 6.
* The class depends on s only, not on λ.
* Only level-6 (respectively level-2) newforms occur.

**Lean.** For 3 ∤ r, `ThetaLift.GeneralLift.gen_modular` already proves modularity of the explicit lift of
G/η^j on Γ₀(6) for every j < 24 prime to 6 and every λ ≥ 2. `genLift_U_dvd` gives the U_ℓ-kernel transfer.
For 3 | r a new theta kernel is needed: the χ₁₂ kernel is replaced by the η³ = Σ(−4/x)x q^{x²/8} type, at level 2.
Dicks (arXiv 2603.06997, "arbitrary characters") may supply it. **[G]**

The analogue of weight ℓ−3 is weight ℓ−r−2.

## 3. The theta cycle and the target (answer to (2)) [P]

1. Let F be in class C_r(ℓ) with a_ℓ(F) ≡ 0 mod 𝔩. Then w(F̄) = ℓ−r−2, because the next lower weight in the
   class is −r−1 < 0.
2. Lemma T, with k = ℓ−r−2 ≥ 4, gives w(θ^{r+3}F̄) = r+5. This is the same Jochnowitz argument, and it is valid
   for 4 ≤ k ≤ ℓ−1.
3. Euler's criterion turns the eigenvalues of F into
   * u₂ = (2/r′)·2^{(r+3)/2}, where r′ = r if 3 ∤ r and r′ = r/3 if 3 | r;
   * u₃ = (12/r)·3^{(r+3)/2}, for 3 ∤ r only.
4. These are the U₂ and U₃ eigenvalues of the weight-(r+5) Yang class of s = r, which is the Shimura image of
   η^{−r}S_{r+3}(SL₂ℤ). The dependence on ℓ cancels.
5. That class contains a newform iff S_{r+3}(SL₂ℤ) ≠ 0, so it is empty exactly for r ∈ {1, 3, 5, 7, 11}.

**The obstruction at the target.** The target space is the full M_{r+5}(Γ₀(N_r)), including the Eisenstein part.
* Decompose it over ℚ into joint U₂,U₃ blocks b. Put g_b = gcd(P₂,b(u₂), P₃,b(u₃)).
* The operator Π_b(α_b P₂,b(U₂) + β_b P₃,b(U₃)) annihilates the space and has integer coefficients.
* Its value at (u₂,u₃) is Π_b g_b. This is the weight-six "1296" certificate generalized.
* `target.gp`, log `target.log`:

| r | weight, level | (u₂, u₃) | target-class newforms | primes dividing Π g_b (full space) |
|---|---|---|---|---|
| 1 | 6, Γ₀(6) | (4, 9) | none | 2, 3 |
| 3 | 8, Γ₀(2) | 8 | none | 2, 3, 5, 7 |
| 5 | 10, Γ₀(6) | (−16, −81) | none | 2, 3 |
| 7 | 12, Γ₀(6) | (32, −243) | none | 2, 3 |
| 9 | 14, Γ₀(2) | −64 | 2.14.a (a₂ = −64, a₃ = −1836) | exact (0) |
| 11 | 16, Γ₀(6) | (−128, 2187) | none | 2, 3, 13 |
| 13 | 18, Γ₀(6) | (−256, 6561) | 1 newform | exact |
| 15 | 20, Γ₀(2) | −512 | 1 newform | exact |
| 17 | 22, Γ₀(6) | (1024, −59049) | 1 newform | exact |
| 19 | 24, Γ₀(6) | (−2048, −177147) | 1 newform | exact |
| 21 | 26, Γ₀(2) | 4096 | 1 newform, quadratic field | exact |
| 23 | 28, Γ₀(6) | (8192, 1594323) | 1 newform | exact |

All the exceptional primes in the "none" rows are less than r+6. The task's naive guess was right about weight
r+5 at level 6, but not about the sign class. The non-ordinary-at-43 form with (a₂, a₃) = (−16, 81) has class
(+1, −1). The r = 5 target is (+1, +1), which is empty.

## 4. Predicted exceptional primes (answer to (3))

`nonord_target.gp` (log `nonord_target.log`) lists the primes r+6 ≤ ℓ ≤ 10⁴ with ℓ | N(a_ℓ(G_r)):

| r | target newform | predicted ℓ |
|---|---|---|
| 9 | 2.14.a, a₂ = −64 | **29, 263** |
| 13 | weight 18, level 6 | none |
| 15 | weight 20, level 2 | none |
| 17 | weight 22, level 6 | 2269, 7853 |
| 19 | weight 24, level 6 | none |
| 21 | weight 26, level 2, ℚ(√106705) | 521 |
| 23 | weight 28, level 6 | 151 |

Tests:

* **d_ℓ(r) directly with `dlr.py`.**
  * r = 7, ℓ ≤ 83: all 0 (`dlr_r7.log`).
  * r = 9, ℓ ≤ 61: 0 except **d₂₉(9) = 1** (`dlr_r9.log`).
  * r = 11 and r = 13, ℓ ≤ 61: all 0 (`dlr_r11_13.log`).
* **Half-integral side with `halfU.py`**, the rank of U_{ℓ²} mod ℓ on η^{−s}S_{k′} (`halfU.log`, `sweep300_r3.log`, `sweep160.log`):
  * singular at (9, 29), (9, 263) and (23, 151);
  * invertible at neighbouring primes and at the controls (5, 43) and (1, 29);
  * full sweeps for r = 3 with ℓ ≤ 300 and for r ∈ {5,7,9,11,13} with ℓ ≤ 160: the only singular case is (9, 29), with corank 1. This is exactly the prediction.

Mechanism for the converse: if ℓ | a_ℓ(G_r), then θ^{ℓ−r−4}Ḡ_r is a U_ℓ-killed eigenform of filtration ℓ−r−2
in class C_r(ℓ). So T_{ℓ²} on 𝒮_r has a zero eigenvalue mod ℓ, and X̄|_{V_r} is singular. That d_ℓ(r) ≥ 1 then
follows is checked at (9, 29) only. In general it also needs D̄(M̄) ⊄ S_odd. **[N]**

## 5. Proof for r ∈ {3, 5, 7, 11} (answer to (4))

Fix r ∈ {3, 5, 7, 11} and ℓ ≥ r+6 prime.

1. **[P]** Lemma 2_r: D̄(M̄_{ℓ−1}) ⊆ V_r.
2. **[P]** Dictionary: X̄|_{V_r} = U_{ℓ²} ≡ T_{ℓ²} on 𝒮_r.
3. **[C]** Yang's theorem (Theorem 1 for r = 5, 7, 11; the (r,6) = 3 analogue for r = 3). Then
   det(T_{ℓ²} | 𝒮_r(ℤ)) = ±Π_F a_ℓ(F) over the newforms F ∈ C_r(ℓ) of weight ℓ−r−2.
   * Only the characteristic-zero eigenvalue correspondence is used, plus integrality of T_{ℓ²} on the Miller lattice.
   * Lean alternative for 3 ∤ r: `gen_modular`, the U₂/U₃ eigenvalues of the explicit lift (`U_lift`) and triangularity, as in `LiftReduction`.
4. **[P]** If some a_ℓ(F) ≡ 0 mod 𝔩, then θ^{r+3}F̄ is a nonzero form in M̄_{r+5}(Γ₀(N_r)) with (U₂,U₃) = (u₂,u₃).
   The integral annihilator of §3 gives Π g_b · θ^{r+3}F̄ = 0. But Π g_b involves only primes < r+6 ≤ ℓ.
   This is a contradiction.
5. So T_{ℓ²} is invertible, V_r ⊆ S_odd, and d_ℓ(r) = 0.

Status:
* **Conditional only on Yang** for r = 5, 7, 11.
* For r = 3, conditional on Yang's (r,6) = 3 case, whose precise statement is to be checked. **[G]**
* r = 1 is the existing Lean theorem.

What uses oddness of r:
* ℓ−r−1 is even, so 𝒮_r has half-integral weight and a Shimura lift exists.
* s is odd, which is used in the class computation of Lemma 2_r and in the multiplier ν_η^{−s}.
* For even r the analogous space has integral weight with a character of order dividing 12. It contains CM forms such as η(4z)⁶ and η(6z)⁴, and their a_ℓ vanish at inert ℓ.
  * The r = 2 failures in `dlr_r2to7.log` are all at ℓ ≡ 3 (mod 4).
  * The r = 4 failures are all at ℓ ≡ 2 (mod 3).

## 6. Lean changes needed

* **Definitions.**
  * Parametrize `jj ℓ` by s = rℓ mod 24 and `halfWt ℓ` by λ = (ℓ−r−2)/2.
  * Parametrize `eig2`/`eig3` by u-values, `intLattice` by η^{−s}S_{k′}, and `Lam`/`dEll` by BLMT's D_r, X_r and k = ((r+1)/2)(ℓ−1).
* **BWDictionary.** Generalize to `X_on_V_r`, using Φ^rη^r = η(ℓ²z)^r.
* **Lemma 2_r.** Generalize `D_image` with the j/c bookkeeping above and the hypothesis ℓ ≥ r+6.
* **ThetaCycle / BinaryFiltrationCycle.**
  * Generalize `theta_four_binaryRep` to start at ℓ−r−2 and reach r+5 after r+3 steps.
  * `WeightEightOrdinarity` (ℓ−5 → 8) is already a second instance of this.
* **Weight r+5 certificates.** Analogues of `ModularWeightSix*` are needed for M₁₀, M₁₂ and M₁₆(Γ₀(6)) (dimensions 11, 13 and 17).
  * Each needs an integral eta basis and kernel-checked U₂/U₃ matrices, plus the scalar Π g_b.
  * The level-6 binary model gives the basis in every even weight already (`EvenWeightForms`).
* **Signs.**
  * Replace the Euler-criterion lemma q⁴(q/ℓ)q^{(ℓ−5)/2} = q² by q^{r+3}(q/ℓ)q^{(ℓ−r−4)/2} = q^{(r+3)/2}, multiplied by (q/r′) where it occurs.
  * Generalize `legendre_two_eq` and `legendre_three_eq` to t ≡ −s.
* **r = 3 only.** New level-2 modularity, with a theta kernel for η³ and the twist (−4/·). This is the largest new piece.
  The rest of the level-2 target is trivial: S₈(Γ₀(2)) is one-dimensional with U₂ = −8 ≠ 8.

## Files

* `yangclass.gp` and `grid.gp` → `grid.log`: Shimura classes.
* `target.gp` → `target.log`: weight r+5 obstruction.
  * Printing artifact: each displayed U₂ charpoly has a spurious trailing "0" appended, so "x - 40" means x − 4. The gcd values are unaffected.
* `nonord_target.gp` → `nonord_target.log`: predicted primes.
* `halfU.py` and `sweep.py` → `halfU.log`, `sweep300_r3.log` and `sweep160.log`: U_{ℓ²} rank.
* `dlr_r7.log`, `dlr_r9.log` and `dlr_r11_13.log`: d_ℓ(r).
