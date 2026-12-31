# Appendices A and C

Appendix A establishes three minimax lower bounds and constructs a common class of laws. Appendix C allows the regularized restricted fit to attain the infimum within C/n.

## Proof index

The [detailed arguments](Arguments.md) follow the restriction examples, the three lower-bound experiments, the common class in Proposition A.1 and the regularized fit in Proposition C.1. Each step links to its Lean proof.

## Assumptions and quantifiers

|Topic|Mathematical scope|
|---|---|
|Support and densities|Fixed bounded supports contain positive-volume rectangles. Both marginals have densities and the conditional response density is uniformly bounded. Measurable versions may differ on null sets. A joint design density is unnecessary. Normalized volume preserves exact topological supports whenever they support absolutely continuous marginals. Isolated points of zero volume do not qualify.|
|Structural class|Fix positive radii, u=p_x/d_x>1/2, w=p_w/d_w≥u and τ∈(0,1). The restriction norm takes an infimum over Sobolev extensions. The baseline h★ lies strictly inside the ball. Compact support permits smooth zero extension of v. A common lower bound for every null function bounds the infimum without uniqueness.|
|Local conditions|For finite smoothness take 1≤d_R≤d_x, p_R≥p_x and 0≤r≤⌊p_R⌋. Permute coordinates and set m=d_R, allowing a zero-dimensional complement. Lean writes the order as m·(p_R/d_R). Infinite smoothness requires only geometric separation and interior slack. The dense experiment needs no local extension.|
|Sieves and entropy|Specify nonempty restricted sieves, inclusion, pointwise measurability of scores and approximation under uniform X separately. The best approximation need not exist. Upper entropy uses q∈[0,4/3], with zero for logarithmic entropy. The lower index η=d_R/p_R can vary independently or equal q. Zero means infinite smoothness.|
|Worst cases|Different laws can attain the two suprema. Fix positive density bounds, radii and α∈(0,1), choose c_α>0, minimize over tests for each n and take the liminf. Some results allow all α<1. Binary tests belong to the larger randomized class with values in [0,1].|
|C.1|Use the model, grid, entropy, approximation, level and seven literature inputs of Theorem 3.2. The nonnegative λ_n is eventually at most A/n. One C>0 works for every positive n, sample, selected dimension and competitor. The rule is independent of the law. The variance event is uniform over all laws, size over null laws and power over separated alternatives.|

Assumptions 3.1 and 3.2 specify the sampling and local conditions. Assumptions 3.3 and 3.4 govern the common class. The restricted sieves are nonempty by construction. See [FourierPrimitives](../../AHT/LowerBound/FourierPrimitives.lean) and [FixedMarginals](../../AHT/Common/Support/FixedMarginals.lean).

## Proposition A.1

**Order of choices.** Fix positive integer degrees and any admissible tie order. Choose one pair of bases. For every a≥0 with w>3/4+a/d_x choose geometry and approximation constants before α and n. Constants may depend on a. The bases are common to all a. See [AHT.Common.Minimax](../../AHT/Common/Minimax.lean) and [AHT.Common.Support.Cases](../../AHT/Common/Support/Cases.lean).

**Laws and replacements.** `fullClass` requires absolutely continuous marginals. The lower bound first holds with both uniform marginals on general and rectangular supports and then extends by inclusion. Replacing Y scales every candidate moment by λ. Mixing full observations scales them by ω because the W marginals agree. Conditional on (X,W) use posterior weights. Taking infima without attainment gives separation constant ωc_α=ωλc. See the [auxiliary results](../../scripts/AppendixAC.lean).

**Step 1.** On general supports use affine maps on specified interior regions and an almost everywhere invertible measure-preserving map elsewhere. Normalize the complement, apply coordinatewise sigmoids and interlace binary digits. Floor expansions terminate in zeros at dyadic points, and every tail contains a zero, giving an injection. The atomless image CDF and quantile invert almost everywhere. Composition restores mass. For rectangles the proof also checks individual BRS columns. Population Grams are identities. Forward gain bounds the cross matrix and reverse gain bounds projection of the retained space without decay. Complete-level comparisons allow arbitrary tie order.

**Step 2.** Orthogonal ring directions are pure weight splines. The bound on ring volume times squared supremum makes the transition density nonnegative. At a=0 the damping operator is the identity and the coupling can have a singular component. A measure-preserving pairing map transports the resulting operator to the instrument cube.

**Step 3.** Correct the finitely many small blocks by avoiding determinant roots, then choose a sufficiently deep start. Both the primitive operator and the correction annihilate the damped directions. Factor the attenuation on the right and choose the geometric lower bound before ω. At ties use the complete upper level in the forward direction and surjectivity on the complete lower level in reverse. The finite blocks include J=1. See [AllDimensions](../../AHT/Common/Support/AllDimensions.lean).

**Step 4.** On each rescaled cube, integrated Walsh functions and low-degree polynomials span the restrictions. Endpoint conditions allow the test functions to extend by zero. The ideal dimension ratio has liminf at least 10/4. Bounding the losses from coarse coordinates and sparse digits gives m_test≥2m_loc. Only finitely many space pairs occur.

**Step 5.** Fix the exterior permutations. On each chosen child write the centered monomial coefficients of the local and test functions. The local projection matrix is affine in the subtree moments, with factor L^(−s−1) and an additional factor c for the averaged operators. The reverse direction transposes the moments.

**Step 6.** Descending mixed derivatives and Walsh orthogonality give dim E_I≤1+(m_loc−1)|I|/k. The highest mixed derivative on the test side yields row dimension at least m_test|I|/k. Maximize the sum of the image dimensions over all subsets. At a nonzero kernel vector the corresponding subspace has dimension at least two because the constant column has nonzero image. A single rank-one perturbation raises that image dimension. At each subset a rank-sized minor in fixed bases remains nonzero near zero by determinant continuity. This proves full column rank. See [RankSum](../../AHT/Common/Pairing/RankSum.lean) and [Coefficients](../../AHT/Common/Pairing/Coefficients.lean).

**Step 7.** Under Q₀, a fixed address visits distinct nodes with independent uniform permutations. Fubini gives a zero mean for the centered moment matrix. Conditional on the root, swapping partners yields outer products spanning the matrix space. Varying two subtrees and taking finite differences rules out a nonzero polynomial vanishing on the moment set. Apply this result in each argument.

**Step 8.** Contraction bounds the eigenvalues of NᵀN by one. A local gain below ε gives determinant at most ε². The [monomial coefficient map](../../AHT/Common/Pairing/Monomials.lean) gives the Euclidean norm for polynomials in the matrix entries. Compactness bounds this norm away from zero for the local determinants. For each i≤j take k independent trees with common law Qᵢ. Expanding h levels costs at most (1−p)^(−N_h) and each joint prefix has probability (L!)^(−N_h). Keep one subtree per tree. Invertible affine substitution gives a coefficient lower bound η and the recursion qⱼ(t)≤γqⱼ(t/η). For t<δη^m, m iterations give qⱼ(t)≤γ^m. Removing conditioning at levels 1 through s leaves independent Q_max(j−s,0) subtrees. A finite union bound and compactness give one tree for every node. See [JointRecursion](../../AHT/Common/Pairing/JointRecursion.lean) and [JointSelection](../../AHT/Common/Pairing/JointSelection.lean).

**Step 9.** Use the paired operator with ring averaging on the origin block. On the other blocks the average is constant and the averaged input stays in the local space. Apply the adjoint to the transported input for the reverse bound. Zero extension and addition of squared norms yield the common gain cε. See [tree pairing](../Pairing.md).

**Step 10.** Transport constants and smooth perturbations inside affine regions. At low degree interpolation and Young's inequality absorb half the principal term, leaving K^(−w). Enlarge constants for small K. Conditional Jensen and the density bound give O(J_R^(−3/4)) for any null solution. Pull tests back through one parameter-independent kernel per observation.

## Examples, lemmas and Theorem 3.1

- Use the integral baseline, the stated derivative orders and directional convexity. Mixed differences act on the full additive function even with overlapping blocks. Anchor the partially linear component and use one zero-mean factor per block. `Blocks t` holds exactly when every `t k` is proper. See [AppendixAC](../../scripts/AppendixAC.lean). The shared profile equals the exponential on the open interval and zero elsewhere. Permutations require a nontrivial group and the index argument a perpendicular direction. Only the three entropy proofs require a nondegenerate closed box. Pointwise measurability and q≤4/3 remain separate assumptions. [AHT.Examples.Models](../../AHT/Examples/Models.lean) · [AHT.Examples.Box.Classes](../../AHT/Examples/Box/Classes.lean)
- A.1 places mass above 1/2 at −1/(4L²) and matches through order L, including constants. A.2 uses the Cai–Low input for symmetric measures and the positive Bernstein limit. Lean proves endpoint mixing and subsequent bounds. A.3 and A.5 share `Individual`. A.3 uses `boundary` without Cai–Low. A.5 uses `threshold` with `CaiLow`. [AHT.LowerBound.Individual](../../AHT/LowerBound/Individual.lean) · [AHT.LowerBound.Three](../../AHT/LowerBound/Three.lean)
- A.3 uses opposite tails, the coordinate constant 1/32 and factor J after taking roots. A.4 uses opposite signs within independent pairs and disjoint supports to cancel cross products. A.5 uses like-signed tails and the strip gives a second moment of order δ_J/J. Good sets leave margin ≥5c_DΔ/32. Compare unconditional priors in TV before subtracting bad probabilities. [AppendixAC](../../scripts/AppendixAC.lean)
- The one-sided Hoeffding cost in A.3 is ≤exp(−J/8). In A.5 the two absolute means cost ≤4exp(−2J(c_DΔ/32)²) by two-sided Hoeffding. For Cη≤1 and s=p_R/d_R use grid multiplier C₁=16^(1/(s+1)). Then Cnδ/J≤L/128≤L/(16e) and TV≤n^(1−4log16).
- Both finite-order entries use the two priors and all three rates. Fix the smallest separation constant and take the largest term separately at each n. The lemma `three_rates` gives randomized risk liminf ≥(3+α)/4. At infinite smoothness the dense term eventually dominates n^(−1/2)(log n)^(−3/2) and n^(−1). [AppendixAC](../../scripts/AppendixAC.lean)

## Proposition C.1

**Integration.** The [mixed volume](../../AHT/Raw/MixedVolume.lean) sums continuous section volumes over discrete tuples. Assume 0<|𝒳|<∞. The two extreme cases give Lebesgue and counting measure. In gasoline demand only the transit indicator is discrete, so the volume is the [sum of the two section volumes](../../AHT/Raw/MixedVolume.lean) at zero and one.

**Criterion and tolerance.** In [Raw.mixed_volume_selected](../../AHT/Raw/MixedPenalty.lean), one C>0 bounds the gap by C/n against every feasible candidate. A denotes the sieve approximation constant. Integrate squared error and take the infimum over [affine functions](../../AHT/Raw/AffinePenalty.lean). Individual values may be infinite, but the zero function gives a finite bound. The [normalization identity](../../AHT/Raw/MixedPenalty.lean) divides by mixed volume and identifies the result with the infimum over integrable errors under the probability measure. The [zero-variance rule](../../AHT/Raw/MixedPenalty.lean) leaves Q unchanged.

[Raw.finite_volume_selected](../../AHT/Raw/Approximate.lean) allows any reference measure of finite positive mass. On a bounded support with nonempty interior [Raw.approximate_volume_measurable](../../AHT/Raw/Approximate.lean) divides the Lebesgue integral by volume.

**Measurability.** The test uses fitted values at sample points on the selection event. Measurable versions suffice for measurable rejection. Jointly measurable functions and measurable coefficients on a fixed measurable finite basis satisfy this condition. Measurability of abstract indices alone need not imply measurable evaluation. [AHT.Raw.Approximate](../../AHT/Raw/Approximate.lean) · [AppendixAC](../../scripts/AppendixAC.lean)

**Size comparison.** For each null law fix the deterministic comparator h_n of B.11. At pairs of the deterministic upper grid omitted from the scan the proof takes the fit to be h_n. The fitted criterion then equals the comparator criterion. At selected pairs the regularized inequality and the nonnegative penalty give Q(fit)≤Q(h_n)+λ_n P_n(h_n)+C/n. The auxiliary values leave the original rejection rule unchanged by `extend_rejection`. The lemmas `near_comparison`, `comparator_bound` and `comparator_size` carry the inequality through the size proof. See [Main.Approximate](../../AHT/Main/Approximate.lean).

**Uniform error.** For t=1/(4f̄), variance below t²/24 has probability ≤4/⌊n/2⌋ simultaneously over dimensions. Elsewhere λ_n≤A/n and penalty ≤M allow C₁=AM+C using the B.11 comparator h_n. After multiplication by n and division by τ(1−τ)√J the error is O(1/√J), uniformly o((log log n)^(−3/4)). The square-root cost √C₁/√n is absorbed by n^(−3/7). The size bound holds uniformly over null laws and solutions. [AHT.Computation.RegularizedSize](../../AHT/Computation/RegularizedSize.lean) · [AHT.Size.Restricted](../../AHT/Size/Restricted.lean) · [AppendixAC](../../scripts/AppendixAC.lean)

**Power.** Intersect the selection event of B.13 with the simultaneous lower bound of B.14. On this event the selected pair belongs to the grid and its regularized fit is feasible. Evaluating the bound at that fit gives the same uniform power and separation rate. See [Main.Power](../../AHT/Main/Power.lean). Empty nulls give size zero. Empty alternatives give power one and miss probability zero.

**Numerical scope.** `Raw.mixed_volume_implemented` takes 9√dₓ/n. A computed solution requires a bound relative to the entire sieve. Termination, small changes between iterates and local optimality alone cannot establish that bound. [AHT.Raw.MixedPenalty](../../AHT/Raw/MixedPenalty.lean)

## External results and proof dependencies

The lower bound uses Cai–Low, common-class approximation uses Sande, Manni and Speleers and Rychkov, and the entropy examples use Nickl–Pötscher. Proposition C.1 inherits seven probability inequalities from B. Each result enters as an explicit parameter.

The [proof paths](paths.json) show which intermediate results each argument uses. Each list starts at a theorem and follows references in its proof to a supporting declaration. The [proof index](../proofs.json) records the literature inputs for each variant separately.

See [Verification](../Modules.md#verification) to check the paths and the supplementary proofs.
