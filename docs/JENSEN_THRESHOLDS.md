# Exact Jensen (higher-order Turán) thresholds for p(n) at degrees 6–11

**Result.** Let `J^{d,n}(X) = Σ_{j=0}^{d} C(d,j) p(n+j) X^j`. Then

* `J^{6,n}` is hyperbolic (all roots real) for every `n ≥ 610`, and `J^{6,609}` is not. So **N(6) = 610**.
* `J^{7,n}` is hyperbolic for every `n ≥ 908`, and `J^{7,907}` is not. So **N(7) = 908**.
* `J^{8,n}` is hyperbolic for every `n ≥ 1269`, and `J^{8,1268}` is not. So **N(8) = 1269** (2026-12-22).
* `J^{9,n}` is hyperbolic for every `n ≥ 1701`, and `J^{9,1700}` is not. So **N(9) = 1701** (2026-12-22).
* `J^{10,n}` is hyperbolic for every `n ≥ 2210`, and `J^{10,2209}` is not. So **N(10) = 2210** (2026-12-22).
* `J^{11,n}` is hyperbolic for every `n ≥ 2787`, and `J^{11,2786}` is not. So **N(11) = 2787** (2026-12-22).

**Convention.** This is the Larson–Wagner convention: `N(d)` is the least `N` with `J^{d,n}` hyperbolic for all
`n ≥ N`. In it, `N(2) = 25` (Nicolas; DeSalvo–Pak), `N(3) = 94` (Chen–Jia–Wang; Larson–Wagner), and
`N(4) = 206`, `N(5) = 381` (Larson–Wagner, Res. Number Theory 2019, Thm 1.1). `docs/FRONTIER_FINDINGS.md` §3 lists
the *last failing* `n` instead (24, 93, 205, 380, 609, 907). That is the same data shifted by one. The pipeline
below independently reproduces `N(2..5)` = 25, 94, 206, 381 exactly.

**Literature.** Larson–Wagner state (§3, Remark) that their Hankel-determinant method does not reach `d = 6`:
"A code for d = 6 with s = 16 did not finish within 36 hours". GORZ (PNAS 2019) prove only that the
polynomials are eventually hyperbolic. Larson–Wagner's general bound `(3d)^{24d}(50d)^{3d²}` is astronomically
large. I searched (Nov 2026) and found no proof of `N(6)` or `N(7)` for `p(n)`. (Dec 2026: 610, 908, 1269 are cited as the Griffin–Ono–Rolen–Zagier numerical values in arXiv:2612.05761; a Zenodo record, He 2026, doi:10.5281/zenodo.25026431, claimed exact values to degree 32 but was removed by Zenodo on 2026-12-18 and could not be read.) (The values `N_PL(6) = 102` and
`N_PL(7) = 136` in the literature are for *plane* partitions.)

## Evidence levels (updated 2026-11-03: the tail is now formalized)

| Statement | Level |
|---|---|
| **`N(6) = 610`**: `J^{6,n}` hyperbolic ∀ `n ≥ 610`, not at `609` | **(1) Lean, axiom-clean, unconditional** (`JensenThreshold.jensen6_threshold_unconditional`, `Final.lean`) |
| **`N(7) = 908`**: `J^{7,n}` hyperbolic ∀ `n ≥ 908`, not at `907` | **(1) Lean, axiom-clean, unconditional** (`JensenThreshold.jensen7_threshold_unconditional`) |
| tail `JensenTail 6 1259`, `JensenTail 7 1676` | (1) Lean, axiom-clean (`jensen6_tail`, `jensen7_tail`) |
| finite range `610 ≤ n ≤ 1258` (d=6), `908 ≤ n ≤ 1675` (d=7); failures at 609 / 907 | (1) Lean, axiom-clean (`jensen{6,7}_finite`, `jensen{6,7}_fails`) |
| one-box soundness `Tail.box_sound` (any `d` with the Newton identity) | (1) Lean, axiom-clean |
| Tails for `d = 2..5` from `n₀ = 198, 380, 643, 973` + exact root counts below (independent re-proof of `N(2..5)`) | (3) ball-arithmetic computation (`tail_cert.py`) + exact Python Sturm counts; not formalized |
| **`N(8) = 1269`**: `J^{8,n}` hyperbolic ∀ `n ≥ 1269`, not at `1268` | **(1) Lean, axiom-clean, unconditional** (`JensenThreshold.jensen8_threshold_unconditional`, 2026-12-22) |
| tail `JensenTail 8 2300` (36 boxes, U ≥ 123); finite range `1269 ≤ n ≤ 2299` (1031 certificates); Laguerre failure at `x = −65/67` | (1) Lean, axiom-clean (`jensen8_tail`, `jensen8_finite`, `jensen8_fails`) |
| **`N(9) = 1701`**: `J^{9,n}` hyperbolic ∀ `n ≥ 1701`, not at `1700` | **(1) Lean, axiom-clean, unconditional** (`JensenThreshold.jensen9_threshold_unconditional`, 2026-12-22) |
| tail `JensenTail 9 3065` (58 boxes, U ≥ 142, high-precision checker `TailHP`); finite range `1701 ≤ n ≤ 3064` (1364 certificates); Laguerre failure at `x = −635/653` | (1) Lean, axiom-clean (`TailHP.jensen9_tail`, `jensen9_finite`, `jensen9_fails`) |
| **`N(10) = 2210`**: `J^{10,n}` hyperbolic ∀ `n ≥ 2210`, not at `2209` | **(1) Lean, axiom-clean, unconditional** (`JensenThreshold.jensen10_threshold_unconditional`, 2026-12-22) |
| tail `JensenTail 10 4400` (95 boxes, U ≥ 165, `TailHP`); finite range `2210 ≤ n ≤ 4399` (2190 certificates); Laguerre failure at `x = −42/43` | (1) Lean, axiom-clean (`TailHP.jensen10_tail`, `jensen10_finite`, `jensen10_fails`) |
| **`N(11) = 2787`**: `J^{11,n}` hyperbolic ∀ `n ≥ 2787`, not at `2786` | **(1) Lean, axiom-clean, unconditional** (`JensenThreshold.jensen11_threshold_unconditional`, 2026-12-22) |
| tail `JensenTail 11 5800` (168 boxes, U ≥ 190, `TailHP`); finite range `2787 ≤ n ≤ 5799` (3013 certificates); Laguerre failure at `x = −97/99` | (1) Lean, axiom-clean (`TailHP.jensen11_tail`, `jensen11_finite`, `jensen11_fails`) |
| `N(12..14)` table in FRONTIER_FINDINGS | (4) numerics only |

`#print axioms` for every headline theorem: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no new
`axiom`, no `native_decide`; all computation is kernel `decide +kernel`. The only analytic input about `p(n)`
is the repo's own Lean theorem `Rademacher.p_sub_main_le` (`|p(n) − Mmain n| ≤ Kc·e^{U/2}`), so the result
depends on nothing outside the repository and Mathlib.

## Lean (directory `RamanujanTau/JensenThreshold/`)

`#print axioms` for every headline theorem gives only `[propext, Classical.choice, Quot.sound]`. The code uses no
`sorry`, no new axioms and no `native_decide`. The finite range is checked with kernel `decide +kernel`.

| Module | Contents |
|---|---|
| `Table.lean` | `ptP B N`: Euler's pentagonal recurrence with `p(m)` stored in `B`-bit slots of one natural number, so lookups are single GMP kernel operations. The `ok` flag records that every value lies in `[0,2^B)`. **`ptP_spec`**: `ok → look B (ptP B N).T m = #(Nat.Partition m)` for `m ≤ N`. It reuses `partition_pentagonal_recurrence` and the `LogConcave` pentagonal-index lemmas. `iterPT` / `ptP_of_seg` verify the table in segments of 200, which keeps each kernel check small. |
| `Basic.lean` | `jensen d n : ℝ[X]`; `Hyperbolic P := card P.roots = P.natDegree`; `JensenTail d n₀ := ∀ n ≥ n₀, Hyperbolic (jensen d n)`; `natDegree_jensen` (`= d`). **`hyperbolic_of_alternating`**: `d+1` increasing points with alternating signs give hyperbolicity (IVT + root counting). **`laguerre_of_hyperbolic`**: a real-rooted `P` of degree `d` satisfies `(d−1)P'(x)² ≥ d P(x)P''(x)`, proved by induction over the root multiset. `not_hyperbolic_of_laguerre`. Scaled evaluations at `x = −u/v` as integer sums. |
| `Cert.lean` | Integer certificate checkers `checkPts`, `checkAll`, `lagOK`, with soundness lemmas `hyperbolic_of_checkPts` and `not_hyperbolic_of_lagOK`. |
| `Data6.lean`, `Data7.lean` | Generated by `scripts/jensen/gen_lean.py`: packed-table literals, 622 (d=6) and 768 (d=7) sign certificates (7 or 8 rationals `−u/v`, denominators ≤ 100), and the Laguerre points. |
| `Jensen6.lean`, `Jensen7.lean` | `tab6_eq`/`tab7_eq` (the table, by segments), `jensen{6,7}_finite`, `jensen{6,7}_fails`, `jensen{6,7}_threshold` (conditional form). d = 6 now runs to `n ≤ 1258` (649 certificates). |
| `Final.lean` | `tail_of_boxes`, **`jensen6_tail`**, **`jensen7_tail`**, **`jensen6_threshold_unconditional`**, **`jensen7_threshold_unconditional`**. |
| `Tail/Defs.lean` | Light-import computable part: fixed-point intervals `Iv` (`[lo/2^192, hi/2^192]`, outward rounding), the integer `(1/U, 1/(U−1))`-polynomial data `Pz m` of `f^{(m)}` for `f(s) = log Mmain(n+s)`, the box checker `checkBox d K N` (one definition per interval: `bIt`, `bc2`, `bdel`, `bPhi0`, `bg0`, `bIrho`, …, `bgam`, `bG`), and `coverOK`. |
| `Tail/Interval.lean`, `Tail/IvLemmas.lean` | Soundness of every interval operation (`mem_add`, `mem_mul`, `mem_inv`, `mem_sqrt`, `mem_pow`, …) and of the composite routines (`mem_evalQIv`, `mem_sumIv`, `mem_powFact`, `mem_prodT`, `mem_recIv`). |
| `Tail/Calculus.lean` | `taylor_bounds` (Taylor remainder bounds along an explicit `HasDerivAt` chain, by monotonicity); `gs` = Leibniz chain for `e^φ` with `gs_hasDerivAt`; homogeneity `gs_scale`. |
| `Tail/Model.lean` | `fch U₀ m` = `m`-th derivative of `s ↦ F(√(U₀²+as))`, **`fch_hasDerivAt`** (a generic derivative lemma for `(u,w)`-polynomials plus merging); `evalZ_eq_Q` (factor `U^{-(2m−1)}`). |
| `Tail/Setup.lean`, `Tail/Link.lean` | `δ = √(−f''(0)/2) = (a/2)t₀³√c₂`, `A = f'(0)`, `φ`, `Φ_m = φ^{(m)}/δ^m` and their closed forms in `t₀ = U^{-1/2}`, `ρ = U(s)/U₀`; `uk 1 (n+j) = √(U₀² + a j)`, `Mmain = (Kc/2)e^{F(U)}`, the relative error `\|p/Mmain − 1\| ≤ 2U³e^{−U/2}/(U−1)`, exponential lower bounds. |
| `Tail/Box1.lean`, `Tail/Box2.lean` | Interval membership of every real quantity; `taylor_g`, `eps_scaled`, `gam_mem`, `G_mem`, `eval_jensen_eq` (`J(e^{−A}(δx−1)) = Mmain(n)·δ^d·G(x)` via the Newton identity); **`box_sound`**. |
| `Tail/Newton.lean`, `Tail/Cover.lean` | Newton forward-difference identity for d = 6, 7; `coverOK_spec`, `t0_le_tmax` (π > 3.14159 ⇒ `t₀(n) ≤ t_max` for `n ≥ n₀`). |
| `Tail/Data6.lean`, `Tail/Data7.lean`, `Tail/Check6.lean`, `Tail/Check7.lean` | Generated boxes (16 for d=6 covering `U ≥ 90.9991`, 25 with per-box test points for d=7 covering `U ≥ 104.998`; last box `t₀ ∈ [0, ·]` is infinite) and the kernel checks `boxes{6,7}_ok`, `cover{6,7}_ok`. |

Exact statements of the finite parts and the conditional forms (the tails `JensenTail 6 1259`, `JensenTail 7 1676`
are now proved, `jensen6_tail`, `jensen7_tail`, giving the unconditional `jensen{6,7}_threshold_unconditional` in
`Final.lean`):

```lean
theorem jensen6_finite {n : ℕ} (h1 : 610 ≤ n) (h2 : n ≤ 1258) : Hyperbolic (jensen 6 n)
theorem jensen6_fails : ¬ Hyperbolic (jensen 6 609)          -- Laguerre fails at x = −24/25
theorem jensen6_threshold (htail : JensenTail 6 1259) :
    (∀ n, 610 ≤ n → Hyperbolic (jensen 6 n)) ∧ ¬ Hyperbolic (jensen 6 609)
theorem jensen7_finite {n : ℕ} (h1 : 908 ≤ n) (h2 : n ≤ 1675) : Hyperbolic (jensen 7 n)
theorem jensen7_fails : ¬ Hyperbolic (jensen 7 907)          -- Laguerre fails at x = −79/82
theorem jensen7_threshold (htail : JensenTail 7 1676) :
    (∀ n, 908 ≤ n → Hyperbolic (jensen 7 n)) ∧ ¬ Hyperbolic (jensen 7 907)
```

Here `jensen d n = Σ_{j ≤ d} C(C(d,j)·#(Nat.Partition (n+j))) X^j`. Since `natDegree = d`, `Hyperbolic` means exactly
`d` real roots counted with multiplicity.

**Cost** (`lake env lean`, this machine):

* `Jensen6.lean`: 28 s, peak RSS 4.4 GB (about 2.4 GB of that is the imported environment).
* `Jensen7.lean`: 44 s, 4.6 GB.
* `Table`, `Basic` and `Cert` are a few seconds each.

The old `List.getD` table `LogConcave.ptab` needs 38 s and 8.4 GB for `p(700)` alone. That is why the packed
table exists.

## The tail argument (formalized; originally level 3)

**Input.** Let `U_m = π√((2/3)(m − 1/24))` and `M(m) = K e^{U_m}(U_m−1)/(2U_m³)`. Then
`|p(m) − M(m)| ≤ K e^{U_m/2}` for `m ≥ 2` (Lean: `Rademacher.p_sub_main_le`). Hence `p(m) = M(m)(1+ε_m)` with
`|ε_m| ≤ 2U³e^{−U/2}/(U−1)`.

**Normalization.** Fix `n` and set `f(s) = log M(n+s)` for real `s`. Let `A = f'(0)`, `δ² = −f''(0)/2`,
`φ(s) = f(s) − f(0) − As`, and `w_j = p(n+j)e^{−Aj}/M(n) = e^{φ(j)}(1+ε_{n+j})`. The Newton forward-difference
identity `Σ_j C(d,j)(Z−1)^j w_j = Σ_k C(d,k) Δ^k w(0) (Z−1)^k Z^{d−k}` gives

```
J^{d,n}(e^{−A}(δx − 1)) = M(n) δ^d G(x),    G(x) = Σ_k C(d,k) γ_k x^{d−k} (δx − 1)^k,    γ_k = Δ^k w(0)/δ^k.
```

As `n → ∞` we have `γ_k → Y_k(0,−2,0,…) = (d/dy)^k e^{−y²}|₀`, and `G` tends to the Hermite-type polynomial
`T_6 = x⁶ − 30x⁴ + 180x² − 120` (for d = 7, `T_7 = x⁷ − 42x⁵ + 420x³ − 840x`).

**Enclosures.** Three facts give interval enclosures of the `γ_k`:

* **B-spline (Peano kernel) form.** `Δ^k g(0) = ∫_0^k M_k(t) g^{(k)}(t) dt`, where `M_k ≥ 0` has mass 1, mean
  `k/2` and variance `k/12`. Taylor-expanding about `k/2` (the linear term integrates to zero) gives
  `γ_k ∈ [e^φ Y_k(Φ)](k/2) + (k/24)δ² · hull_{[0,k]}[e^φ Y_{k+2}(Φ)]`.
* **Faà di Bruno.** `Y_k` is the complete Bell polynomial and `Φ_m = φ^{(m)}/δ^m`.
* **Exact derivatives.** With `h = 1/U`, we have `f^{(m)} = R_m(h)U^{1−2m}`, where the `R_m` are exact rational
  functions (`derivs.py`; e.g. `R_2 = a²(6h³−12h²+6h−1)/(4(h−1)²)`, `a = 2π²/3`). Hence
  `Φ_m = R_m(h_s)/Q^{m/2} · ρ^{1−2m} · U_0^{1−m/2}`, where `Q = −R_2(h_0)/2` and `ρ = U_s/U_0 ∈ [1, √(1+ad/U_0²)]`.
  Also `Φ_1 = s f''(θ)/δ` and `Φ_0 = s² f''(θ)/2`. All of these are evaluated in `arb` ball arithmetic
  over a box of `U_0`.

The term from `ε` contributes at most `2^k ε_max/δ^k ≤ 2^k · 2U³e^{−U/2}/(U−1) · U^{3k/2}/Q^{k/2}`. This bound
decreases in `U` for `U > 3d + 10`.

**Certificate.** Cover `U_0 ∈ [U_start, ∞)` by geometric boxes, the last one infinite: `h_0 ∈ [0, 1/U_lo]`,
with `U_0^{1−m/2} ∈ [0, U_lo^{1−m/2}]`. On each box, check in ball arithmetic that `G` has the sign pattern of
`T_d` at `d+1` rational points. The points are fixed Hermite midpoints, or the root-midpoints of the box's
midpoint polynomial in `adaptive` mode. A strict sign alternation gives `d` distinct real roots of `G`, hence
of `J^{d,n}`.

**Sanity check.** At `n = 3000` the enclosures contain the exact values of `G` computed from `p(n+j)`. For
example, `G(0) = −101.11113…` lies in `[−101.1111 ± 0.0076]`.

**Thresholds reached** (`tail_cert.log`): `J^{d,n}` is hyperbolic for every `n ≥ n₀(d)`:

| d | U_start | n₀(d) | boxes | infinite box from U = | Larson–Wagner's n₀ |
|---|---|---|---|---|---|
| 2 | 36 | 198 | 20 | 88 | — |
| 3 | 50 | 380 | 20 | 123 | 344 |
| 4 | 65 | 643 | 20 | 160 | 572 |
| 5 | 80 | 973 | 20 | 196 | 2316 |
| **6** | 90 | **1232** | 40 | 561 | (method did not finish) |
| **7** | 105 | **1676** | 60 | 1815 | — |

Below `U ≈ 89` (d = 6) the bottleneck is not the Hermite approximation but the crude Lehmer error `K e^{U/2}`,
because `δ^{−6} ~ U⁹` multiplies it. A sharper explicit tail (the `k = 2` Rademacher term) would lower `n₀`. That
is not needed: the finite range is already cheap.

**Finite range** (`finite_check.py`, about 1 min):

* Exact root counts (sympy `count_roots`: integer Sturm/Vincent, no floating point) for `1 ≤ n < n₀(d)`,
  `d = 2..7`, give last failures 24, 93, 205, 380, 609, 907.
* For d = 6 and 7 the script writes rational sign-alternation certificates for `N(d) ≤ n < n₀(d)`, verified
  exactly in integer arithmetic. The Lean kernel re-checks them.
* It also writes the Laguerre-violation points at `n = N(d) − 1`.

## Reproduce

```
cd scripts/jensen
python3 tail_cert.py 6 90            # or: python3 tail_cert.py 7 105 adaptive   (each < 1 s)
python3 finite_check.py              # exact counts d=2..7, writes certs_d6.json, certs_d7.json
python3 gen_lean.py 6; python3 gen_lean.py 7
cd ../.. && lake build RamanujanTau.JensenThreshold.Jensen6 RamanujanTau.JensenThreshold.Jensen7
```

`RamanujanTau.JensenThreshold.Final` (and hence these modules) has since been added to the root import `RamanujanTau.lean`.

## How the formalized tail works (differences from `tail_cert.py`)

The Lean certificate uses the same normalization `G(x) = Σ_k C(d,k) γ_k x^{d−k}(δx−1)^k`, `γ_k = Δ^k w(0)/δ^k`,
but encloses `γ_k` by a **one-sided Taylor expansion at 0** of `g = e^φ` to order `K = d + 3`:
`Δ^k g(0) = Σ_{i<K} g^{(i)}(0)/i!·Δ^k[j^i](0) + Δ^k R`, with `Δ^k[j^i](0) = 0` for `i < k` (kernel-checked) and
`|R_j| ≤ sup|g^{(K)}|·j^K/K!`. At `s = 0` one has `Φ₀ = Φ₁ = 0`, `Φ₂ = −2` exactly, and
`Φ_m(0) = Q_m(u₀,ω₀)·t₀^{m−2}/c₂^{m/2}`. The derivatives `g^{(i)}` come from the Leibniz chain
`g_{k+1} = Σ C(k,i) g_{k−i} φ_{i+1}`, so no Bell polynomials or Peano kernels are needed. Over `s ∈ [0, d]`, the
values `Φ₀, Φ₁` come from Taylor bounds on `f''` and `Φ_m` from the `ρ`-scaled closed form. The Lehmer error
uses `e^{−x} ≤ 1/Σ_{i<60} x^i/i!` on finite boxes and `e^{−x} ≤ 60!/x^{60}` on the infinite box.
`scripts/jensen/proto.py` is the ball-arithmetic prototype of exactly this scheme, and
`scripts/jensen/gen_tail.py` chooses the boxes (requiring margin > 2). Each of the 16 (d=6) and 25 (d=7) boxes is
then re-checked by the kernel.

**Kernel cost** (`lake build`, one process):

| Module | Time | Peak RSS |
|---|---|---|
| `Tail/Check6` | 121 s | 3.7 GB |
| `Tail/Check7` | 933 s | 5.5 GB |
| `Jensen6` | ~30 s | 4.4 GB |
| `Jensen7` | 44 s | 4.6 GB |

The soundness files take a few seconds to a minute each.

## Reproduce (tail)

```
cd scripts/jensen
python3 gen_tail.py 6 91 ; python3 gen_tail.py 7 105 a     # writes RamanujanTau/JensenThreshold/Tail/Data{6,7}.lean
python3 finite_check.py ; python3 gen_lean.py 6 ; python3 gen_lean.py 7
cd ../.. && lake build RamanujanTau.JensenThreshold.Final
```

## Remaining gaps

None for d = 6, 7: both thresholds are unconditional, axiom-clean Lean theorems. The same machinery
(`box_sound` is generic in `d` given the Newton identity) would give Lean proofs of `N(2..5)` and of `d = 8, …`.
For each degree that needs the Newton identity at that `d`, boxes from `gen_tail.py`, a finite table to `n₀ + d`,
and a Laguerre point. This has not been done. For `d ≥ 8` the kernel cost of the d = 7 box check (15 min) is the
main obstacle.

## Degree 8 (2026-12-22)

Reproduction: `python3 tail_cert.py 8 120 adaptive` (ball-arithmetic tail from n ≥ 2189);
`python3 gen_tail.py 8 123 adaptive` (Lean boxes; the start U = 121 fails the exact Lean checker on its first box, U = 123
passes); `python3 finite_check.py 8` (exact Sturm counts for 1 ≤ n < 2300, last failure 1268, 1031 sign certificates,
max denominator 978); `python3 gen_lean.py 8`. Lean: `Tail/Data8`, `Tail/Check8` (`checkBox 8 11 60`, kernel check
≈ 96 min, 7 GB), `newton8` in `Tail/Newton`, `Data8`, `Jensen8`, `Final.jensen8_tail`, `Final.jensen8_threshold_unconditional`.
Modules were compiled individually with `lake env lean`; a full root `lake build` has not been run for this update.

## Degree 9 (2026-12-22)

Reproduction: `python3 tail_cert.py 9 135 adaptive` (ball-arithmetic tail from n ≥ 2770);
`python3 gen_tail.py 9 142 adaptive` (U = 140 fails the exact Lean checker on box 0, U = 142 passes);
`python3 gen_check.py 9` (per-box check file); `python3 finite_check.py 9` (exact Sturm counts for 1 ≤ n < 3065,
last failure 1700, 1364 sign certificates, max denominator 980); `python3 gen_lean.py 9`.

Two changes to the tail checker were needed:

* **Precision.** With the fixed-point resolution `2^-192` of `Tail/Defs`, the three boxes nearest `t₀ = 0`
  (t₀ ≤ 0.0102) fail: the true exponential error `ε` (about 10^-133) rounds up to one unit (about 10^-58) and is then
  multiplied by `2^k δ^-k ∼ t₀^-27`, giving error terms of 10^3–10^5 at `k = 9`. With `S = 2^256` all 58 boxes pass. (`TailHP` now uses `S = 2^320`, raised for degree 11; the degree-9 and degree-10 checks were re-run and pass at `2^320`.)
  `Tail/Defs` is upstream of about 200 other modules (GORZ, Hafner, Selberg, …), so instead of changing `S` there,
  `TailHP/` is a mechanical copy of the soundness chain (`Calculus` … `Cover`) in namespace `JensenThreshold.TailHP`
  with only `S` changed (files identical up to the namespace; checked with `diff`). Degrees 6–8 still use `Tail`.
* **Per-box checking.** One `decide +kernel` over the whole list (`boxes9.all (checkBox 9 12 60) = true`) ran for
  over 4.5 hours without finishing. `TailHP/Check9` (from `gen_check.py`) proves one theorem per box and combines
  them; the whole file checks in about 18 minutes (11 min CPU, 1.9 GB).

Lean: `TailHP/Data9`, `TailHP/Check9`, `TailHP/Tail9` (`tail_of_boxes`, `jensen9_tail`), `Data9`, `Jensen9`,
`Final.jensen9_threshold_unconditional`. `#print axioms` for `jensen{6,7,8,9}_threshold_unconditional`:
`[propext, Classical.choice, Quot.sound]`. Modules were compiled individually with `lake env lean`; a full root
`lake build` has not been run for this update.

## Degree 10 (2026-12-22)

Reproduction: `python3 gen_tail.py 10 165 adaptive` (95 boxes; U = 160 fails in Python already);
`python3 gen_check.py 10`; `python3 finite_check.py 10` (exact Sturm counts for 1 ≤ n < 4400, last failure 2209,
2190 sign certificates, max denominator 901, 5 min); `python3 gen_lean.py 10`. The boxes need only n₀ = 4138; n₀ = 4400
was chosen so that U could rise to about 170 without redoing the finite range. All 95 boxes were first screened
with `#eval` of the exact Lean checker (16 min), then kernel-checked per box. Lean times: `Data10` 4 min, `Jensen10`
8 min (9.4 GB), `TailHP/Check10` 5 min (6.2 GB), `TailHP/Tail10` (with `newton10`) 1 min.
`#print axioms jensen10_threshold_unconditional`: `[propext, Classical.choice, Quot.sound]`. Modules compiled
individually with `lake env lean`; no full root `lake build`.

## Degree 11 (2026-12-22)

Reproduction: `python3 gen_tail.py 11 190 adaptive` (166 boxes; U = 185 fails in Python);
`python3 split_boxes.py 11 2 1 12` (168 boxes, see below); `python3 gen_check.py 11`; `python3 finite_check.py 11`
(exact Sturm counts for 1 ≤ n < 5800, last failure 2786, 3013 sign certificates, max denominator 943, 9 min);
`python3 gen_lean.py 11`. The boxes need n₀ = 5487; n₀ = 5800 leaves room for U up to about 195.

The `#eval` screen of the exact Lean checker at `S = 2^256` failed 20 of the 166 boxes:

* boxes 148–165 (the 18 nearest t₀ = 0): the same rounding problem as degree 9, now with `δ^-k ∼ t₀^-33`. All pass
  at `S = 2^320` (and at 2^384), so `TailHP/Defs` was raised to `S = 2^320`, and the `TailHP` chain and the degree-9 and
  degree-10 checks were rebuilt and re-checked.
* boxes 1 and 12: each failed one exact sign test (box 1 at point 3) although the Python ball check reported a margin of
  about 5·10^4, so the stored points differ from the ones Python checked; not diagnosed further. `split_boxes.py`
  replaced each with two halves with fresh adaptive points; all four pieces pass.

Lean times: `Data11` 11 min, `Jensen11` 23 min (12.4 GB), `TailHP/Check11` 13 min (168 per-box theorems),
`TailHP/Tail11` (with `newton11`) 1 min; rebuilt at `S = 2^320`: `Check9` 3 min, `Check10` 6 min.
`#print axioms jensen{6,…,11}_threshold_unconditional`: `[propext, Classical.choice, Quot.sound]`. Modules compiled
individually with `lake env lean`; no full root `lake build`.
