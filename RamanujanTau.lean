import RamanujanTau.Basic
import RamanujanTau.BosonicFockSpectrum
import RamanujanTau.Cylindric.Slices
import RamanujanTau.SmallValues
import RamanujanTau.Multiplicativity
import RamanujanTau.HeckeRecurrence
import RamanujanTau.HeckeTheory
import RamanujanTau.HeckeEigenform
import RamanujanTau.HeckeOperator
import RamanujanTau.HeckeConstruction
import RamanujanTau.HeckeReps
import RamanujanTau.OctonionBridge
import RamanujanTau.E8Eisenstein
import RamanujanTau.EllipticHecke
import RamanujanTau.Deligne
import RamanujanTau.Lehmer
import RamanujanTau.LehmerReduction
import RamanujanTau.EulerFactor
import RamanujanTau.HeckePowers
import RamanujanTau.Gegenbauer
import RamanujanTau.Congruences
import RamanujanTau.Congruences.Sigma
import RamanujanTau.Congruences.Mod2
import RamanujanTau.Congruences.Mod3
import RamanujanTau.Congruences.Mod5
import RamanujanTau.Congruences.Mod7
import RamanujanTau.Congruences.Mod23
import RamanujanTau.MathlibBridge
-- Bridge to Mathlib's modular discriminant: leading q-expansion coefficients (coeff 0 = 0, coeff 1 = 1)
import RamanujanTau.DiscriminantBridge
-- τ(n) ≡ σ₁₁(n) mod 691: the M₁₂ relation E₄³ = E₁₂ + (432000/691)·Δ, 691·[qⁿ]E₄³ = 65520σ₁₁ + 432000τ(n)
import RamanujanTau.Mod691
import RamanujanTau.MockTheta5
import RamanujanTau.MockTheta5Series
import RamanujanTau.MockTheta5Lemmas
import RamanujanTau.MockTheta5Defs
import RamanujanTau.MockTheta5Bailey
import RamanujanTau.MockTheta5QBinom
import RamanujanTau.MockTheta5BaileyPair
import RamanujanTau.MockTheta5BaileyLemma
import RamanujanTau.MockTheta5QChu
import RamanujanTau.MockTheta5BaileyChain
import RamanujanTau.MockTheta5BaileyQ
import RamanujanTau.MockTheta5BaileyTier3
import RamanujanTau.MockTheta5JacobiTriple
import RamanujanTau.MockTheta5JacobiBilateral
import RamanujanTau.MockTheta5JacobiFinite
import RamanujanTau.MockTheta5JacobiLimit
import RamanujanTau.MockTheta5JacobiCauchy
import RamanujanTau.MockTheta5JacobiBilateralize
import RamanujanTau.MockTheta5DurfeeRect
import RamanujanTau.MockTheta5DurfeeInf
import RamanujanTau.MockTheta5DurfeeBase
import RamanujanTau.MockTheta5DurfeeQ
import RamanujanTau.MockTheta5JacobiAssembly
import RamanujanTau.MockTheta5CauchySum
import RamanujanTau.MockTheta5ZProj
import RamanujanTau.MockTheta5ZConv
-- The bilateral Jacobi triple product (JTP L8 capstone)
import RamanujanTau.MockTheta5JacobiL8
-- A Gauss/Jacobi theta evaluation (the z=1 corollary)
import RamanujanTau.MockTheta5GaussTheta
-- The alternating Jacobi theta evaluation (the z=-1 corollary)
import RamanujanTau.MockTheta5AltTheta
-- Euler's pentagonal number theorem (statement side; proof = pending substitution build)
import RamanujanTau.MockTheta5Pentagonal
-- Parity decomposition of the theta series (combining the z=±1 evaluations)
import RamanujanTau.MockTheta5ThetaCombination
-- Euler's distinct = odd partition theorem (generating-function form)
import RamanujanTau.MockTheta5EulerDistinctOdd
-- Even/odd factorization of (q;q)_∞ and distinct=odd made manifest
import RamanujanTau.MockTheta5EvenOdd
-- Odd-index pairing (distinct odd parts × odd parts)
import RamanujanTau.MockTheta5OddPairing
-- Distinct even/odd split
import RamanujanTau.MockTheta5DistinctSplit
-- Gauss theta in classical product form (Cauchy/Euler sum=product)
import RamanujanTau.MockTheta5GaussProduct
-- Alternating theta in classical product form
import RamanujanTau.MockTheta5AltProduct
-- Partial-theta representation of the Euler product
import RamanujanTau.MockTheta5EulerPartialTheta
-- Partial-theta representation of (-q^2;q^2)_inf
import RamanujanTau.MockTheta5DistinctEvenTheta
-- The classical (product-form) Jacobi triple product
import RamanujanTau.MockTheta5ClassicalJTP
-- The Bailey-transform limit (Rogers-Ramanujan engine)
import RamanujanTau.MockTheta5BaileyTransform
import RamanujanTau.MockTheta5BaileyQTransform
import RamanujanTau.MockTheta5BaileyQPairA
import RamanujanTau.MockTheta5BaileyQPairB
import RamanujanTau.MockTheta5F0Pair
import RamanujanTau.MockTheta5BaileyRR1
import RamanujanTau.MockTheta5EulerCauchy
import RamanujanTau.MockTheta5LaurentEval
-- Ramanujan's partition congruence p(5n+4) ≡ 0 (mod 5): the arithmetic heart (kernel-clean)
import RamanujanTau.PartitionCongruenceMod5
-- Jacobi's cube identity (q;q)³ = Σ(−1)ᵐ(2m+1)q^{m(m+1)/2}: statement side + rung-2 check
import RamanujanTau.MockTheta5JacobiCube
-- Triangular JTP stone 1: the bilateral theta Σ zⁿ q^{n(n−1)/2} (RHS series of the triangular JTP)
import RamanujanTau.MockTheta5TriangularTheta
-- Triangular JTP stone 2: one-sided ∏(1+z qⁱ), projected base-q Cauchy identity zProj_triProdQInf
import RamanujanTau.MockTheta5TriangularProd
-- Triangular JTP stone 2b: shifted one-sided ∏_{i≥1}(1+z qⁱ), projected Cauchy q^{C(k+1,2)}/(q;q)_k
import RamanujanTau.MockTheta5TriangularProd2
-- Triangular JTP stone 3 (part A): the (1+z) factorization triProdQInf = (1+z)·triProdQ1Inf
import RamanujanTau.MockTheta5TriangularJTP
-- Triangular JTP stone 3C stage 1: the Cauchy sum objects TZ, TZ1inv (for the z-convolution)
import RamanujanTau.MockTheta5TriangularConv
-- Triangular JTP stone 3 CAPSTONE: the bilateral triangular JTP (q;q)∞·∏(1+zqⁱ)·∏(1+z⁻¹qⁱ) = Σ zⁿq^{n(n−1)/2}
import RamanujanTau.MockTheta5TriangularBilateral
-- Jacobi cube stone 4: d/dz|_{z=−1} functional L; series side L(triTheta) = jacobiCubeSum
import RamanujanTau.MockTheta5JacobiCubeProof
-- Euler pentagonal stone 1: the shifted theta pentTheta = Σ zⁿ q^{(3n²−n)/2} (RHS of the base-q³ JTP)
import RamanujanTau.MockTheta5PentTheta
-- Euler pentagonal engine: E3 dilation (q↦q³) + base-q³ Durfee identity E3(rectInf n)=1/(q³;q³)∞
import RamanujanTau.MockTheta5PentEngine
-- Euler pentagonal: finite shifted base-q³ product ∏(1+z q^{3i+1}) = Σ q^{3C(k,2)+k}[n,k]_{q³} zᵏ
import RamanujanTau.MockTheta5PentProd
-- Euler pentagonal: z-side product ∏_{i≥0}(1+z q^{3i+1}) in z-outer ring + projected Cauchy zProj_pentProdAInf
import RamanujanTau.MockTheta5PentProdZ
-- Euler pentagonal: z⁻¹-side product ∏(1+z q^{3i+2}) + projected Cauchy zProj_pentProdBInf (e(−k) exponent)
import RamanujanTau.MockTheta5PentProdB
-- Euler pentagonal: convolution foundation — sum-form Cauchy objects PZ/PZ1inv + Durfee recognition pent_rectTerm
import RamanujanTau.MockTheta5PentConv
-- Euler pentagonal: theta-side projection zProj_pentTheta = q^{(3n²−n)/2}
import RamanujanTau.MockTheta5PentThetaProj
-- Euler pentagonal CAPSTONE-JTP: (q³;q³)∞·∏(1+zq^{3i+1})·∏(1+z⁻¹q^{3i−1}) = Σ zⁿq^{(3n²−n)/2}
import RamanujanTau.MockTheta5PentBilateral
-- Euler pentagonal: z=−1 evaluation (products→residue-class products; theta→pentSeries)
import RamanujanTau.MockTheta5PentEval
-- Euler pentagonal CAPSTONE: (q;q)∞ = Σ(−1)ⁿq^{n(3n−1)/2} (euler_pentagonal)
import RamanujanTau.MockTheta5EulerPentagonal
-- Fifth-order mock-theta relation R1: infinite statement + engine scoping
import RamanujanTau.MockTheta5R1
-- p(5n+4): char-5 Frobenius (q;q)∞⁵ ≡ (q⁵;q⁵)∞
import RamanujanTau.MockTheta5Frobenius
-- p(5n+4): (q;q)∞⁴ coefficients at exponent ≡4 (mod 5) vanish mod 5 (the arithmetic heart applied)
import RamanujanTau.MockTheta5Qfac4
-- p(5n+4) ≡ 0 (mod 5) CAPSTONE: 5 ∣ coeff(5n+4)(1/(q;q)∞)
import RamanujanTau.MockTheta5PartitionCongruence
-- p(7n+5) ≡ 0 (mod 7): arithmetic heart over ZMod 7
import RamanujanTau.PartitionCongruenceMod7
-- p(7n+5) ≡ 0 (mod 7) CAPSTONE: 7 ∣ coeff(7n+5)(1/(q;q)∞), via (q;q)⁶ = jacobiCubeSum²
import RamanujanTau.MockTheta5PartitionCongruence7
-- Partition-count bridge: coeff n (1/(q;q)∞) = #(Nat.Partition n); congruences for the honest count
import RamanujanTau.MockTheta5PartitionCount
-- p(11n+6) ≡ 0 (mod 11): third z-derivative of triTheta³ + Winquist specialization + mod-11 heart + Frobenius
import RamanujanTau.PartitionCongruenceMod11
-- Ramanujan's most beautiful identity Σp(5n+4)qⁿ = 5(q⁵;q⁵)⁵/(q;q)⁶, and 25 ∣ p(25n+24)
import RamanujanTau.RamanujanMostBeautiful
-- Dyson's crank (Andrews–Garvan): generating function, equidistribution mod 5 and mod 7
import RamanujanTau.CrankAndrewsGarvan
-- Winquist's identity (lattice form) and the crank mod 11 (Dyson's conjecture, Garvan)
import RamanujanTau.CrankWinquistMod11
-- Ramanujan's mod-7 identity Σp(7n+5)qⁿ = 7E₇³/E⁴ + 49qE₇⁷/E⁸ and 49 | p(49n+47)
import RamanujanTau.Ramanujan7Norm
import RamanujanTau.Ramanujan7Identity
-- Euler's pentagonal recurrence p(n) = Σ(−1)ᵐ(p(n−g₁)+p(n−g₂)) from pentSeries·partitionGF = 1
import RamanujanTau.MockTheta5PentagonalRecurrence
-- Ramanujan's theta functions φ(q)=Σq^{n²}, φ(−q), ψ(q)=(q²;q²)/(q;q²), f(−q)=(q;q)∞ (JTP specializations)
import RamanujanTau.MockTheta5RamanujanTheta
-- Gauss's series form ψ(q) = Σ_{n≥0} q^{n(n+1)/2} (z=1 triangular-JTP double cover, domain-2 cancellation)
import RamanujanTau.MockTheta5PsiSeries
-- Relations among theta functions: φ(q)·φ(−q) = φ(−q²)²
import RamanujanTau.MockTheta5ThetaIdentities
-- Quintuple product identity, stone 1 — the RHS series Σ(z^{3n}−z^{−3n−1})q^{n(3n+1)/2}
import RamanujanTau.MockTheta5QuintTheta
-- Quintuple product, stone 2 (base-q side): the signed one-sided products ∏(1−zqⁱ), ∏_{i≥0}(1−zqⁱ)
import RamanujanTau.MockTheta5QuintProdZ
-- Quintuple product, stone 2 (z²-side): the base-q² signed product ∏_{i≥0}(1−z²q^{2i+1})
import RamanujanTau.MockTheta5QuintProdZ2
-- Quintuple product, stone 3 (RHS objects): the two bracket theta series thetaA, thetaB
import RamanujanTau.MockTheta5QuintBrackets
-- Quintuple product, stone 3 (Bracket 2, part 1): the signed square Cauchy sums SZ2 = jtp2ProdInf, SZ2inv
import RamanujanTau.MockTheta5QuintBracketB1
-- Quintuple product, stone 3 (Bracket 2, part 2): the signed square z-Cauchy convolution
import RamanujanTau.MockTheta5QuintBracketB2
-- Quintuple product, stone 3 (Bracket 2, assembly): qfac2InfL·P_{z²}·P_{z⁻²} = thetaB
import RamanujanTau.MockTheta5QuintBracket2
-- Quintuple product, stone 3 (Bracket 1, part 1): the signed triangular Cauchy sums SZA = qzProdAInf, SZAinv
import RamanujanTau.MockTheta5QuintBracketA1
-- Quintuple product, stone 3 (Bracket 1, part 2): the signed triangular z-Cauchy convolution
import RamanujanTau.MockTheta5QuintBracketA2
-- Quintuple product, stone 3 (Bracket 1, assembly): qfacInfL·P_z·P_{z⁻¹} = thetaA
import RamanujanTau.MockTheta5QuintBracket1
-- Quintuple product, stone 3 (capstone infrastructure): z-shift lemmas
import RamanujanTau.MockTheta5QuintConv
-- Quintuple product, stone 3 (capstone): the per-term shift formula
import RamanujanTau.MockTheta5QuintConv2
-- Quintuple product, stone 3 (capstone): the stabilized per-term sum
import RamanujanTau.MockTheta5QuintConv3
-- Quintuple product, stone 3 (capstone): the quintTheta-side projections
import RamanujanTau.MockTheta5QuintThetaProj
-- Quintuple product, stone 3 (capstone): pentagonal collapse — sign lemmas
import RamanujanTau.MockTheta5QuintCollapse

-- Ramanujan (1913), Squaring the Circle: the 355/113 ≈ π accuracy bound
import RamanujanTau.SquaringTheCircle

-- Quintuple product, stone 3 (capstone): N=0 per-term in closed form
import RamanujanTau.MockTheta5QuintCollapse2

-- Quintuple product, stone 3 (capstone): per-term = E2(pentTermP) correspondence
import RamanujanTau.MockTheta5QuintCollapse3

-- Quintuple product, stone 3 (capstone): the N=0 pentagonal collapse
import RamanujanTau.MockTheta5QuintCollapse4

-- Quintuple product, stone 3 (capstone): the general-N per-term
import RamanujanTau.MockTheta5QuintCollapse5
-- Quintuple product CAPSTONE: full Laurent-coefficient collapse and formal five-factor identity
import RamanujanTau.MockTheta5QuintIdentity

-- Multi-quintuple vanishing research: denominator-free completed-square lattice coordinates
import RamanujanTau.MultiQuintupleVanishing
-- Reusable one-variable (q^a;q^d)_∞ and specialized quintuple product Q(q^i,q^p)
import RamanujanTau.MultiQuintuplePochhammer
-- First exact triple-product theorem: p=7 product vanishes in residues 3, 5, and 6
import RamanujanTau.MultiQuintupleP7
-- Infinite all-canonical family: every nonsquare residue vanishes for every odd p >= 5
import RamanujanTau.MultiQuintupleCanonical
-- Short projective roots give general integral Householder reflections of isotropic lattices
import RamanujanTau.MultiQuintupleRootReflection
-- Projective J-invariant, short-root explanation, and exact affine certificate for p=71
import RamanujanTau.MultiQuintuplePaleySpinor
-- Converse for primitive rational reflections preserving the index-p congruence lattice
import RamanujanTau.MultiQuintupleRootConverse
-- Universal positive/negative short-root transport of all eight bilateral branches
import RamanujanTau.MultiQuintupleRootBranch
-- Exact coefficient bridge from the five Pochhammer factors to Watson's bilateral sum
import RamanujanTau.MultiQuintupleBilateralBridge
-- Finite three-factor convolution and positive/negative short-root cancellation
import RamanujanTau.MultiQuintupleCancellation
-- Explicit infinite sparse family, including composite moduli
import RamanujanTau.MultiQuintupleEisensteinFamily
-- Projective-root transport, uniform Root-to-Vanishing, and the p=71/p=79 instances
import RamanujanTau.MultiQuintupleProjectiveCancellation
import RamanujanTau.MultiQuintupleRootVanishingEquivalence
-- Exact coefficient/shell-balance converse and the isolated rigidity boundary
import RamanujanTau.MultiQuintupleRootVanishingClassification
-- Kernel-checked root exclusion for the first fixed four-dual-shell counterexample
import RamanujanTau.MultiQuintupleDualShellCounterexample
-- Universal norm-3p² certificate that supported Poisson-dual vectors span three-space
import RamanujanTau.MultiQuintupleDualSpanning
-- Exact linear congruence governing cancellation of an antipodal dual pair
import RamanujanTau.MultiQuintupleDualPhase
-- Universal norm-6p² perfect set for reconstruction of an orthogonal dual symmetry
import RamanujanTau.MultiQuintupleDualPerfect
-- Projective dual amplitudes compress from eight phases to one phase with cubic factors
import RamanujanTau.MultiQuintupleDualCompression
-- Complete antipodal shells force opposite-phase balance at every weight
import RamanujanTau.MultiQuintuplePhasePairing
import RamanujanTau.MultiQuintupleShortCoherence
-- Actual dual lifts, unique short partners, and their common orthogonal involution
import RamanujanTau.MultiQuintupleDualShortGeometry
import RamanujanTau.MultiQuintupleSpanningIsometry
import RamanujanTau.MultiQuintupleDualPairingIsometry
-- Integral generating certificates and the reduced-basis length estimates
import RamanujanTau.MultiQuintupleIntegralSpan
import RamanujanTau.MultiQuintupleSmallIsotropicBox
import RamanujanTau.MultiQuintupleShortGeneratorEstimate
-- Unconditional converse for every admissible triple at the exceptional prime 13
import RamanujanTau.MultiQuintupleConverseThirteen
-- Complete universal admissible Root–Vanishing equivalence
import RamanujanTau.MultiQuintupleFullConverse
import RamanujanTau.MultiQuintupleCenteredRoots
-- Odd-divisor eight-class support sieve and mixed p=15 progression vanishing
import RamanujanTau.MultiQuintupleLocalSupport
-- Eight shifted ternary-coset components, Walsh inversion, and exact theta reduction
import RamanujanTau.MultiQuintupleThetaCosets
-- Progression-fiber coherence and rational Householder classification
import RamanujanTau.MultiQuintupleThetaRigidity
-- Affine-index spanning, lattice preservation, and primitive norm classification
import RamanujanTau.MultiQuintupleThetaArithmetic
-- Single ternary-character theta encoding of the eight signed Watson branches
import RamanujanTau.MultiQuintupleThetaCharacter
-- Exact root-or-finite-coefficient certificate normal form for the remaining spectral frontier
import RamanujanTau.MultiQuintupleThetaWitness
import RamanujanTau.RankBailey
import RamanujanTau.RankGF
import RamanujanTau.RankHR2Core
import RamanujanTau.RankHR1
import RamanujanTau.RankHR2Lat
import RamanujanTau.RankHR2Series
import RamanujanTau.RankHR2
import RamanujanTau.RankTheta
import RamanujanTau.RankDissect
import RamanujanTau.RankMod5
import RamanujanTau.RankRamanujan5
import RamanujanTau.RankSpec
import RamanujanTau.RankP2
import RamanujanTau.RankR03
import RamanujanTau.RankMod7a
import RamanujanTau.RankAL
import RamanujanTau.ALChangeZ
import RamanujanTau.ALExt
import RamanujanTau.ALJacobi
import RamanujanTau.ALSplit
import RamanujanTau.ALRank7
import RamanujanTau.ALTheta
import RamanujanTau.ALSplitM
import RamanujanTau.ALThetaCore
import RamanujanTau.ALNormal
import RamanujanTau.ALCoreTest
import RamanujanTau.ALCore7
import RamanujanTau.ALWeier0
import RamanujanTau.ALNewForm
import RamanujanTau.ALClass7
import RamanujanTau.ALRank7Pre
import RamanujanTau.ALRank7Main
import RamanujanTau.ALRankASD7Count
import RamanujanTau.ALRankASD7
import RamanujanTau.RankASD5
import RamanujanTau.SptT
import RamanujanTau.SptSeries
import RamanujanTau.SptGF
import RamanujanTau.SptFinal
import RamanujanTau.RankDiff5
import RamanujanTau.SptMoment
import RamanujanTau.Pow5
import RamanujanTau.Pow5Stage
import RamanujanTau.Pow5Final
import RamanujanTau.Pow7
import RamanujanTau.Pow7B
import RamanujanTau.Pow7Pm
import RamanujanTau.Pow7Mod
import RamanujanTau.Pow7Stage
import RamanujanTau.Pow7Final
import RamanujanTau.DysonM2
import RamanujanTau.Kolberg
import RamanujanTau.RogersRamanujan
import RamanujanTau.RogersRamanujanComb
import RamanujanTau.FourSquaresWZ
import RamanujanTau.FourSquaresLimit
import RamanujanTau.FourSquares
import RamanujanTau.TwoSquares
import RamanujanTau.RRContinuedFraction
import RamanujanTau.RamanujanR5
import RamanujanTau.Legendre
import RamanujanTau.AndrewsGordon
import RamanujanTau.AndrewsGordonAll
import RamanujanTau.Bressoud
import RamanujanTau.TauCongruences
import RamanujanTau.TauBridge
import RamanujanTau.TwoSquaresCor
import RamanujanTau.GollnitzGordonWZ
import RamanujanTau.GollnitzGordon
import RamanujanTau.GollnitzGordon2WZ
import RamanujanTau.GollnitzGordon2
import RamanujanTau.GollnitzGordonComb
import RamanujanTau.DiscriminantQExpansion
import RamanujanTau.TauModular
import RamanujanTau.HeckeCore
import RamanujanTau.HeckeForm
import RamanujanTau.HeckeQExp
import RamanujanTau.TauLSeries
import RamanujanTau.MockTheta5F1Pair
import RamanujanTau.MTC.MTC0
import RamanujanTau.MTC.Zeros1
import RamanujanTau.MTC.Hecke1
import RamanujanTau.MTC.GX1
import RamanujanTau.MTC.ThetaY1
import RamanujanTau.MTC.L5b
import RamanujanTau.MTC.Final1
import RamanujanTau.MTC.F141
import RamanujanTau.MTC.G141
import RamanujanTau.MTC.T141
import RamanujanTau.MTC.Core141
import RamanujanTau.MTC.FCore141
import RamanujanTau.MTC.Ev141
import RamanujanTau.MTC.Z16
import RamanujanTau.MTC.Zeros141
import RamanujanTau.TauHeckeBound
import RamanujanTau.MTC.UDecL2
import RamanujanTau.MTC.F232
import RamanujanTau.MTC.G232
import RamanujanTau.MTC.T232
import RamanujanTau.MTC.Core232
import RamanujanTau.MTC.FCore232
import RamanujanTau.MTC.Ev232
import RamanujanTau.MTC.Zeros232
import RamanujanTau.MTC.HM232Real
import RamanujanTau.TauSmallChecks
import RamanujanTau.Chi0Pair
import RamanujanTau.Chi0Conj
import RamanujanTau.Chi0Bailey
import RamanujanTau.MTC.Chi0Cone
import RamanujanTau.MTC.Chi0Theta
import RamanujanTau.MTC.Chi0D
import RamanujanTau.MTC.Chi0Bridge
import RamanujanTau.MTC.Chi0AL
import RamanujanTau.MTC.Chi0Split
import RamanujanTau.MTC.Chi0Phi
import RamanujanTau.MTC.Chi0Final
import RamanujanTau.Watson.Final
import RamanujanTau.MockTheta3
import RamanujanTau.MockTheta3Watson
import RamanujanTau.MockTheta3Radial
import RamanujanTau.Realize
import RamanujanTau.RRValue
import RamanujanTau.Taylor
import RamanujanTau.MockTheta3Analytic
import RamanujanTau.RamanujanPi
import RamanujanTau.Atkin11Final
import RamanujanTau.ALThetaCore11
import RamanujanTau.Atkin11Weier
import RamanujanTau.Atkin11ModEq
import RamanujanTau.Atkin11Seed.Seeds
import RamanujanTau.HardyRamanujan.Main
import RamanujanTau.Rademacher.FTransform
import RamanujanTau.Rademacher.Bessel
import RamanujanTau.Rademacher.Closed
import RamanujanTau.Rademacher.Classical
import RamanujanTau.LogConcave
import RamanujanTau.AtkinOBrien.Envelope
import RamanujanTau.AtkinOBrien.Induction
import RamanujanTau.AtkinOBrien.Bridge
import RamanujanTau.AtkinOBrien.I2
import RamanujanTau.AtkinOBrien.Newton
import RamanujanTau.FormalGroupLayer.CharP
import RamanujanTau.FormalGroupLayer.HeightTwo
import RamanujanTau.AtkinOBrien.Canonical
import RamanujanTau.AtkinOBrien.Lie
import RamanujanTau.TateCurve.Basic
import RamanujanTau.TateCurve.Hasse
import RamanujanTau.TateCurve.Expand
import RamanujanTau.TateCurve.Laurent
import RamanujanTau.ModP.SwinnertonDyer
import RamanujanTau.LubinQuotient.LieBridge
import RamanujanTau.EllipticFormal.All
import RamanujanTau.CanonicalIsogeny.Integers
import RamanujanTau.Velu.All
import RamanujanTau.WeierstrassSupply.Supply
import RamanujanTau.KatzForms.Concrete
import RamanujanTau.HasseInv.Modular
import RamanujanTau.QuotientHasse.Main
import RamanujanTau.Igusa.Katz
import RamanujanTau.Igusa.Complement
import RamanujanTau.RamanujanODE.Main
import RamanujanTau.Igusa.Unconditional
import RamanujanTau.HeightEll.Reduce
import RamanujanTau.TateFormal.Deligne
import RamanujanTau.HasseInv.Unconditional
import RamanujanTau.BoylanWebb.Main
import RamanujanTau.BoylanWebb.InductionSeq
import RamanujanTau.EllipticI2.Step2
import RamanujanTau.EllipticI2.Step3
import RamanujanTau.EllipticI2.LogHom
import RamanujanTau.UpContraction.Main
import RamanujanTau.UpContraction.TateU
import RamanujanTau.AtkinOBrienFinal.Main
import RamanujanTau.HeckeQExp.Bridge
import RamanujanTau.DBound.Final
import RamanujanTau.VeluLubin.Final
import RamanujanTau.SubgroupSum.All
import RamanujanTau.TateQuot.Main
import RamanujanTau.TateQuot.Link
import RamanujanTau.VLayer.Final
import RamanujanTau.TorsionSpec.Field
import RamanujanTau.VLayer.DBQ
import RamanujanTau.HeckeBridge.Main
import RamanujanTau.HeckeBridge.Final
import RamanujanTau.VeluDescent.Main
import RamanujanTau.SharpHQ.Final
import RamanujanTau.UBound.Cp
import RamanujanTau.ConjAlg.HConj
import RamanujanTau.TateAdd.Final
import RamanujanTau.ConjAlg.NoKer
import RamanujanTau.AtkinOBrienMain.Main
import RamanujanTau.AllQuotients.Final
import RamanujanTau.AllQuotients.SS
import RamanujanTau.AtkinOBrienMain.Ord
import RamanujanTau.UBSharp.Final
import RamanujanTau.QuotE.Combine
import RamanujanTau.OrdQuot.Atkin
import RamanujanTau.FiniteArithmetic.Orbit
import RamanujanTau.FiniteArithmetic.Partition29
import RamanujanTau.FiniteArithmetic.AllPowers29
import RamanujanTau.FiniteArithmetic.Complete29
import RamanujanTau.FiniteArithmetic.Complete31
import RamanujanTau.FiniteArithmetic.Evaluate29Powers
import RamanujanTau.FiniteArithmetic.WeightedTilings
import RamanujanTau.FiniteArithmetic.FormalSturm
import RamanujanTau.FiniteArithmetic.EnvelopePrecision
import RamanujanTau.FiniteArithmetic.DeterminantRank
import RamanujanTau.FiniteArithmetic.RankLifting
-- Foundations and a conditional reduction only; universal Theorem A remains open in Lean.
import RamanujanTau.TheoremA.LiftedOrdinarity
import RamanujanTau.TheoremA.WeightTwoCoordinates
import RamanujanTau.TheoremA.ReducedLevelSixOrdinarity
import RamanujanTau.TheoremA.LiftReduction
import RamanujanTau.ThetaLift.HermiteIntegral
import RamanujanTau.ThetaLift.EtaProduct
import RamanujanTau.ThetaLift.KernelTerms
import RamanujanTau.ThetaLift.KernelSummable
import RamanujanTau.ThetaLift.KernelCovariance
import RamanujanTau.ThetaLift.KernelGen
import RamanujanTau.ThetaLift.ModularDomain
import RamanujanTau.ThetaLift.HalfExpansion
import RamanujanTau.ThetaLift.StripMeasure
import RamanujanTau.ThetaLift.HermiteBounds
import RamanujanTau.ThetaLift.FourierU
import RamanujanTau.ThetaLift.VIntegral
import RamanujanTau.ThetaLift.KernelFold
import RamanujanTau.ThetaLift.Final
import RamanujanTau.BLBound.Classification
import RamanujanTau.BLBound.RCLift
import RamanujanTau.BLBound.RankGrowth
import RamanujanTau.ThetaLift.LiftKernel
import RamanujanTau.TheoremA.WeightEightOrdinarity
import RamanujanTau.MultiQuintupleFourFortyOneConverse
import RamanujanTau.MultiQuintupleFourFamily
import RamanujanTau.MultiQuintupleFourFiftyThreeConverse
import RamanujanTau.MultiQuintupleFourNinetySevenConverse
import RamanujanTau.MultiQuintupleFourDualLattice
import RamanujanTau.MultiQuintupleFourPrimeGeometry
import RamanujanTau.MultiQuintupleFourPrimeConverse
import RamanujanTau.MultiQuintupleFourReflectionCriterion
import RamanujanTau.MultiQuintupleFourBinaryFamily
import RamanujanTau.MultiQuintupleFourWitnessBound
import RamanujanTau.MultiQuintupleFourWitness2521
import RamanujanTau.MultiQuintupleWitness103
import RamanujanTau.FiniteArithmetic.Rank607Witness
import RamanujanTau.FiniteArithmetic.Rank607Final
import RamanujanTau.FiniteArithmetic.Rank607Structure
import RamanujanTau.FiniteArithmetic.Rank607One
import RamanujanTau.FiniteArithmetic.Rank607Threshold
import RamanujanTau.BLBound.Threshold
import RamanujanTau.FiniteArithmetic.ExactThreshold
import RamanujanTau.FiniteArithmetic.PartitionPrefix
import RamanujanTau.FiniteArithmetic.SmallThreshold
import RamanujanTau.FiniteArithmetic.SmallThresholdFive
import RamanujanTau.FiniteArithmetic.AtkinExact
import RamanujanTau.FiniteArithmetic.AtkinExactPartition
import RamanujanTau.FiniteArithmetic.Rank2At37
import RamanujanTau.FiniteArithmetic.Rank2At41
import RamanujanTau.FiniteArithmetic.Rank2At43
import RamanujanTau.FiniteArithmetic.Rank2At47
import RamanujanTau.FiniteArithmetic.RankSAt53
import RamanujanTau.FiniteArithmetic.RankSAt59
import RamanujanTau.FiniteArithmetic.RankRAt61
import RamanujanTau.FiniteArithmetic.RankRAt67
import RamanujanTau.FiniteArithmetic.RankRAt71
import RamanujanTau.FiniteArithmetic.RankRAt73
import RamanujanTau.FiniteArithmetic.RankRAt79
import RamanujanTau.FiniteArithmetic.RankRAt83
import RamanujanTau.FiniteArithmetic.RankRAt89
import RamanujanTau.FiniteArithmetic.RankRAt97
import RamanujanTau.FiniteArithmetic.RankRAt101
import RamanujanTau.FiniteArithmetic.RankRAt103
import RamanujanTau.FiniteArithmetic.RankRAt107
import RamanujanTau.FiniteArithmetic.RankRAt109
import RamanujanTau.FiniteArithmetic.RankRAt113
import RamanujanTau.FiniteArithmetic.RankRAt127
import RamanujanTau.FiniteArithmetic.RankRAt131
import RamanujanTau.FiniteArithmetic.RankRAt137
import RamanujanTau.FiniteArithmetic.RankRAt139
import RamanujanTau.FiniteArithmetic.PrecisionSquare
import RamanujanTau.FiniteArithmetic.SeedModels
import RamanujanTau.NestedRadical
import RamanujanTau.NestedRadicalClassification
import RamanujanTau.BWSharpAll.Instances
import RamanujanTau.BWSharpAll.Unbounded
import RamanujanTau.BWSharpAll.SeedSurvivalR
import RamanujanTau.Dragonette.Literal
import RamanujanTau.JensenThreshold.Final
import RamanujanTau.TauBound.Unconditional
import RamanujanTau.AtkinSporadic.WeaverUnconditional
import RamanujanTau.AtkinSporadic.Atkin13Main
import RamanujanTau.Andrews.Main
import RamanujanTau.OnoWeaverMore.All
import RamanujanTau.AtkinSporadic.Atkin13Unconditional
import RamanujanTau.Andrews66.Main
import RamanujanTau.Andrews66.Cusps
import RamanujanTau.GaussSign.EtaHeckeAll
import RamanujanTau.Andrews66.OmegaB
import RamanujanTau.AtkinTwisted.All
import RamanujanTau.Andrews66.Printed
import RamanujanTau.MockCusp.Hb
import RamanujanTau.MockCusp.HbFull
import RamanujanTau.GORZ.Main
import RamanujanTau.MockCusp.SharpHb
import RamanujanTau.AndrewsDragonette.Main
import RamanujanTau.AndrewsDragonette.Obstruction
import RamanujanTau.GORZXi.Main
import RamanujanTau.GORZXi.XiUncond
import RamanujanTau.WeilKloosterman.Main
import RamanujanTau.KloostermanL.Main
import RamanujanTau.Stepanov.Salie
import RamanujanTau.StepanovAS.Main
import RamanujanTau.RankinSelberg.Main
import RamanujanTau.GORZXiEff.Main
import RamanujanTau.GORZXiD3.Main
import RamanujanTau.EisensteinReal.Main
import RamanujanTau.GORZXiEff.CVMain
import RamanujanTau.LehmerSmall.Final
import RamanujanTau.EisensteinReal.HoroIdent
import RamanujanTau.LehmerSmall.FinalDeep
import RamanujanTau.LehmerSmall.TauModInstances
import RamanujanTau.Discharge.Congruences
import RamanujanTau.Discharge.Bridge
import RamanujanTau.Discharge.Kloosterman
import RamanujanTau.Discharge.AtkinInputs
import RamanujanTau.LehmerSmall.Lehmer1947
import RamanujanTau.RankinError.Main
import RamanujanTau.RankinError.RSUnfoldProof
import RamanujanTau.RankinError.PowerSaving84
import RamanujanTau.TauDensity.Main
import RamanujanTau.RankinSelbergGeneral.Main
import RamanujanTau.TauDensity.NormFormSharp
import RamanujanTau.TauSigns.Main
import RamanujanTau.RankinErrorGeneral.Main
import RamanujanTau.RankinSharp.Sharp
import RamanujanTau.TauSigns.Sharp
import RamanujanTau.RankinSharpGeneral.Main
import RamanujanTau.KolbergTau.Main
import RamanujanTau.HeckeL.Positivity
import RamanujanTau.HeckeL.Growth
import RamanujanTau.Stirling.Main
import RamanujanTau.HeckeConvex.Main
import RamanujanTau.HeckeConvexGeneral.Main
import RamanujanTau.TauOmega.Main
import RamanujanTau.TauOmega.General
import RamanujanTau.LandauSigns.Main
import RamanujanTau.RankinLandau.Main
import RamanujanTau.KernelPhase.Main
import RamanujanTau.RankinExact.Main
import RamanujanTau.MeanSquare.Main
import RamanujanTau.MeanSquareFull.Main
import RamanujanTau.HardyZeros.Main
import RamanujanTau.TauPartialSums.Main
import RamanujanTau.HardyZerosGeneral.Main
import RamanujanTau.HardyCount.Main
import RamanujanTau.TauPartialSumsSharp.Main
import RamanujanTau.HardyCountLinear.Main
import RamanujanTau.EdgeNonvanishing.Main
import RamanujanTau.TauPNT.Main
import RamanujanTau.HardyCountHafner.Main
import RamanujanTau.WienerIkehara.Main
import RamanujanTau.CriticalMeanSquare.Main
import RamanujanTau.EigenformEdge.Main
import RamanujanTau.CriticalMeanSquareLower.Main
import RamanujanTau.ZeroCount.Main
import RamanujanTau.CriticalMeanSquareAsymp.Main
import RamanujanTau.ZeroCountRvM.Main
import RamanujanTau.GeneralCuspMoments.Main
import RamanujanTau.ZeroFreeRegion.Main
import RamanujanTau.HafnerGeneral.Main
import RamanujanTau.RankinSelbergFE.Main
import RamanujanTau.TauPNTError.Main
import RamanujanTau.TauPNTUncond.Main
import RamanujanTau.GeneralZeros.Main
import RamanujanTau.TauSignsQuant.Main
import RamanujanTau.MeanSquareLeft.Main
import RamanujanTau.TauOmegaPartial.Main
import RamanujanTau.Subconvexity.Main
import RamanujanTau.TauOmegaPM.Main
import RamanujanTau.SubconvexityCond.Main
import RamanujanTau.Voronoi.Main
import RamanujanTau.CramerMeanSquare.Main
import RamanujanTau.SCSProof.Main
import RamanujanTau.SCSSharp.Main
import RamanujanTau.SCSSharp2.Main
import RamanujanTau.SubconvexGeneral.Main
import RamanujanTau.SubconvexGeneral2.Main
import RamanujanTau.SubconvexGeneral3.Main
import RamanujanTau.CuspConj.Main
import RamanujanTau.HafnerProportion.Main
import RamanujanTau.SelbergCoeffs.Main
import RamanujanTau.SelbergCoeffs2.Main
import RamanujanTau.SelbergCoeffs3.Main
import RamanujanTau.Sym2ZeroFree.Main
import RamanujanTau.SelbergDelange.Main
import RamanujanTau.SelbergDelange2.Main
import RamanujanTau.SelbergDelange3.Main
import RamanujanTau.HeckeAFE.Main
import RamanujanTau.HeckeAFE2.Main
import RamanujanTau.HeckeAFE3.Main
import RamanujanTau.SCS2.Main
import RamanujanTau.SCS2Coprime.Main
import RamanujanTau.SCS2Coprime.Main2
import RamanujanTau.SCS2Coprime.Main3
import RamanujanTau.VoronoiTrunc.Main
import RamanujanTau.VoronoiTruncGeneral.Main
import RamanujanTau.VoronoiTruncComplete.Main
import RamanujanTau.VoronoiPointwise.Main
import RamanujanTau.RankinOmega.Main
import RamanujanTau.RankinOmegaPM.Main
import RamanujanTau.ZetaMeanSquare.Main
import RamanujanTau.ZetaCritical.Main
import RamanujanTau.ZetaAFE.Main
import RamanujanTau.GoodSecondTerm.Main
import RamanujanTau.GoodSecondTerm2.Main
import RamanujanTau.TwistedMoment.Main
import RamanujanTau.HafnerMV2.Main
import RamanujanTau.HafnerBridge.Main
import RamanujanTau.HafnerBridge2.Main
import RamanujanTau.QFProof.Main
import RamanujanTau.QFProof2.Main
import RamanujanTau.QFProof3.Main
import RamanujanTau.QFProof4.Main
import RamanujanTau.QFProof5.Main
import RamanujanTau.SelbergKey.Main
import RamanujanTau.SelbergKey2.Main
import RamanujanTau.SelbergKey3.Main
import RamanujanTau.SelbergKey4.Main
import RamanujanTau.SelbergKey5.Main
import RamanujanTau.SelbergKey6.Main
import RamanujanTau.SelbergKeyDiag.Main
import RamanujanTau.SelbergKey7.Main
import RamanujanTau.SelbergKeyDiag2.Main
import RamanujanTau.HafnerFinal.Main
import RamanujanTau.SKQFProof.Main
import RamanujanTau.HafnerFinal.Strip
import RamanujanTau.SvStripB.Main
import RamanujanTau.SvStripA.Main
import RamanujanTau.SvStripC.Main
import RamanujanTau.SvStripD.Main
import RamanujanTau.SvStripE.Main
import RamanujanTau.HafnerFinal.Deligne
import RamanujanTau.HeckeZeros.Main
import RamanujanTau.TauSigns.Limit
import RamanujanTau.Septic.Dissection
import RamanujanTau.Septic.ProductForm
import RamanujanTau.Septic.Page206
import RamanujanTau.MockTheta5All.All
import RamanujanTau.Forty.E02
import RamanujanTau.Forty.E03
import RamanujanTau.Forty.E04
import RamanujanTau.Forty.E05
import RamanujanTau.Forty.E06
import RamanujanTau.Forty.E07
import RamanujanTau.Forty.E08
import RamanujanTau.Forty.E09
import RamanujanTau.Forty.E10
import RamanujanTau.Forty.E11
import RamanujanTau.Forty.E12
import RamanujanTau.Forty.E19
import RamanujanTau.Forty.E28
import RamanujanTau.Septic.Page206Final
import RamanujanTau.Forty.NgTools
import RamanujanTau.Forty.E20
import RamanujanTau.Forty.E21
import RamanujanTau.Septic.SonPage206
import RamanujanTau.Forty.NgOdd
import RamanujanTau.Forty.E13
import RamanujanTau.Forty.E14
import RamanujanTau.Forty.E16
import RamanujanTau.Forty.E17
import RamanujanTau.Forty.E25
import RamanujanTau.Forty.E30
import RamanujanTau.Forty.R11
import RamanujanTau.Forty.W41
import RamanujanTau.Forty.W41b
import RamanujanTau.Forty.E22
import RamanujanTau.Forty.E23
import RamanujanTau.Forty.E24
import RamanujanTau.Forty.QS
import RamanujanTau.Forty.E18
import RamanujanTau.Forty.E19ii
import RamanujanTau.Forty.E27
import RamanujanTau.Forty.E33
import RamanujanTau.Forty.E34
import RamanujanTau.Forty.E16iiA
import RamanujanTau.Forty.E16ii
import RamanujanTau.Forty.E32a
import RamanujanTau.Forty.E32
import RamanujanTau.Forty.E31
import RamanujanTau.Forty.E26a
import RamanujanTau.Forty.E26
import RamanujanTau.Forty.E15
import RamanujanTau.Forty.E29a
import RamanujanTau.Forty.E29b
import RamanujanTau.Forty.E29c
import RamanujanTau.Forty.E29d
import RamanujanTau.Forty.E29
import RamanujanTau.Forty.E28b
import RamanujanTau.Forty.E28c
import RamanujanTau.Forty.E35b
import RamanujanTau.Forty.E35c
import RamanujanTau.Forty.E35
import RamanujanTau.Forty.E28e
import RamanujanTau.Forty.E28g
import RamanujanTau.Forty.E28f
import RamanujanTau.Forty.E28d
import RamanujanTau.Forty.E28ii
import RamanujanTau.Forty.E35d
import RamanujanTau.Forty.E35e
import RamanujanTau.Forty.E35f
import RamanujanTau.Forty.E35g
import RamanujanTau.Forty.E35h
import RamanujanTau.Forty.E15iiA
import RamanujanTau.Forty.E15ii
import RamanujanTau.AxiomRPBridge
