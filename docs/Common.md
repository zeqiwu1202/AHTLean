# Common-class lower bound and BRS construction

`AHT.Common` contains the construction for Proposition A.1. See [Appendix A](LowerBound.md) for the Sobolev spaces used in the lower bound.

## Observation laws and risk

* `Channel`, `Moment` and `Transfer` track the effects of two random replacements on conditional moments, identified sets, separation and testing risk. The second acts independently on each observation and retains it with probability ω. The new moment equals the original moment times the product of the two retention probabilities. Integration conditional on the original sample gives a randomized test independent of the parameter.
* `Tail` constructs replacement observations from a covariate law π and an independent response whose CDF is flat on the relevant interval. `Posterior`, `Density` and `Admissible` construct and bound the conditional density given (X,W) using the Radon–Nikodym derivatives of the two joint laws relative to their mixture. The mixing weights given W and given (X,W) are treated separately.
* `Class`, `Generated`, `Levels` and `Lower` apply the three experiments to the transformed laws. For fixed π with the prescribed marginals, `common_finite` and `common_dense` give `FamilyBound` simultaneously for all levels. The first uses Cai–Low moment matching and the second uses only the dense construction. Geometry and approximation determine the eventual choice of π.

## Singular values

* `Geometry.Projection` and `Geometry.Compression` relate Hilbert space projections to the least singular value in orthonormal coordinates. The matrices of T and V are the transposes of the paper's S and row frame, respectively. The reverse projection uses surjectivity on complete weight levels and contraction before compression.
* `Geometry.Blend` and `Geometry.Repair` exclude the finite set of weights making any small square block singular. If S is invertible and (1−t)D+tS is singular, then −t/(1−t) is an eigenvalue of S⁻¹D. `robust_repair` chooses t first, then ω and a uniform positive bound, before quantifying over the original designs. This also gives perturbation bounds for the forward and reverse projections.
* `Geometry.Attenuation` and `Geometry.Invariant` construct the attenuation operator using Bessel's inequality and convergence of orthogonal series. Passing to the limit in the squared norm formula gives contraction and a lower bound. Positive eigenvalues give surjectivity on every complete finite level. Composing an operator that annihilates all contrasts on the right with attenuation leaves it unchanged.
* In `Geometry.Bounds`, `large_blocks` and `small_blocks` derive the two singular value bounds from the projection and level space conditions. The construction below applies them to the bases and joint laws.

## Counting and ordering

* `BRS.Weight` and `BRS.Jump` establish weight bounds, counts for complete levels and bounds on jumps between adjacent levels. For the last estimate, replace a nonzero first index k by k−cκ(k) and keep the other indices. At most (2t+1)^(d−1) terms have first index zero.
* `BRS.Order` defines the successive selection rule, proves the increment identity for the squared load and constructs a bijection from the natural numbers to the index set. Subsequent bounds use nondecreasing total weight and allow any fixed tie rule.
* `BRS.Cutoff` and `BRS.Scale` place each prefix between two complete levels. The position of a level of weight d(κ+2^(q+h)) lies between 2^(qd) and a constant times 2^(qd). Separate estimates for short prefixes and adjacent scales give rate constants independent of the prefix length.

## Related proofs

See [tree pairing](Pairing.md) for local spaces and [support transformations](Support.md) for the observation laws. The final sections below combine restriction, extension by zero, pairing in both directions and sieve approximation.

## Uniform estimates and local dimensions

* `BRS.Frame`, `BRS.Contrasts` and `BRS.Singular` combine level spaces and projection estimates. Given paired projections, a finite-rank correction and contrasts of pure weight, `uniform_mixing` proves `Good` simultaneously in every dimension. The retained count is max(⌊J/10⌋,1), the instrument dimension is 10J and the attenuation exponent is v=a/d. The mixing probability and lower bound precede the choices of the original design and v.
* `BRS.Sparse`, `BRS.Local` and `BRS.Counts` encode Walsh functions by sets of active bits, numbering from zero at the least significant bit. A univariate index k below κ denotes a polynomial of degree k. For k ≥ κ it denotes digits(k−κ). At fixed dyadic depth q and positive weight factor there are 2^q possible remainders. `sparse_card` uses a bijection with zero padding to bound the number of terms discarded for failing endpoint conditions.
* `BRS.Relative`, `BRS.Ratio` and `BRS.Sizes` prove `local_sizes` for different dimensions and degrees on the two sides with a common block count. At depth ℓ both volume scaling factors equal B^ℓ. For sufficiently large N/B^ℓ, multiplying the free index count by B^ℓ gives at most 2.1N, and multiplying the test count by B^ℓ gives at least 0.47N. Hence m′≥2m in both directions. All four index families lie in a fixed finite box.

## BRS bases and finite-rank correction

* `Spline.Knots`, `Spline.Continuous`, `Spline.Germ` and `Spline.Nested` construct monomials and truncated powers in knot insertion order and prove linear independence. Polynomial coefficients near the origin identify the initial segment. The pieces around an interior knot cannot come from one polynomial. Orthogonalization uses mathlib's `gramSchmidtNormed`. Each L² element of the finite-dimensional spline space has a chosen continuous representative.
* `Spline.Grid`, `Spline.Detail` and `Spline.Coarse` construct a unit function u using fine-grid truncated powers starting at 1/2. Subtract a multiple of the truncated power at the right endpoint to cancel the leading coefficient. This leaves κ right endpoint constraints, κ+1 polynomial tests and 2^j−1 knots in (1/2,1). Take 2^j>2κ and set h₀=j+1 to obtain a nonzero solution. `Spline.Dilation`, `Spline.Rescale` and `Spline.Band` use change of variables, orthogonal sums and normalization to show that the dilated spline has only weight κ+2^(q+h₀).
* `Spline.Tensor`, `Spline.Products` and `Spline.Constant` prove orthogonality and truncation properties for the uniform law on the unit cube and construct `brs` and `Detail.contrasts`. The multivariate contrasts have mean zero, norm one and the specified pure weight. The first column is one on the cube and all others have mean zero.
* `Kernel.Balanced`, `Kernel.Correction`, `Kernel.Bilinear` and `Kernel.Diagonal` construct a correction of rank N+1 for any N. Taking N=J₀−1 gives T_* in the paper. Compactness allows a choice of δ giving a nonnegative density with uniform marginals. Integrating L² functions under the joint measure yields a diagonal compression with entries 1,δ,…,δ. All required square blocks are invertible and the operator annihilates all sufficiently late contrasts.

## Ring averages and nonnegative transition kernels

* `Kernel.Flat`, `Kernel.Rings` and `Kernel.Cover` construct disjoint rings covering the unit cube except the origin. The L² functions constant almost everywhere on each ring form a closed subspace with orthogonal projection given by ring averages. Each contrast is supported on its ring.
* `Kernel.LocalMeasure`, `Kernel.OnRings`, `Kernel.Series` and `Kernel.Join` use the density 1/|E|−θ(1−λ)φ(x)φ(y) on each ring E relative to the product of restricted measures. Unattenuated rings use the constant term alone. A compact bound on a continuous representative of the univariate detail function gives a uniform θ ensuring nonnegativity. The sum of the bilinear integrals represents A−θ(I−Dₐ).
* `Kernel.Transition`, `Kernel.Push`, `Kernel.Markov`, `Kernel.Localized` and `Kernel.Strength` add the identity transition with weight c=θ/(1+θ), then push the law forward by the measure-preserving map. Since A annihilates contrasts, the resulting joint law represents UR_cDₐ. `choose_transition` chooses c before the pairing map, initial level and attenuation exponent.

## Restriction, extension by zero and pairing

* `Pairing.Binary` and `Pairing.Primitive` construct real integrated Walsh columns. Each dyadic interval contributes a signed difference of truncated powers divided by κ!. `Walsh.Refinement` bisects each parent interval, preserves higher bits and checks cancellation at the midpoint. `Walsh.Inverse` inverts the finite Walsh matrix to recover differences of truncated powers, then recovers each power working back from the right endpoint.
* `Walsh.Axis`, `Walsh.Pull` and `Walsh.Restriction` prove that local affine substitution cannot increase weight. Each L² element in a complete level has a single continuous representative with a linear expansion in the local free columns on every subcube. The identity holds pointwise on the closed cubes.
* `Walsh.PushAxis` and `Walsh.Extension` use the cancellations in `Pairing.Endpoints` to extend by zero on each axis. On a finer common grid the weight still uses the original column's minimum depth. For each test column `extend_test` gives a continuous function within the global weight bound that equals the column on its own cube and vanishes on all other cubes.
* `Walsh.Profiles`, `Walsh.Collection` and `Walsh.UniformBlocks` index by the four possible index sets and collect both pairings across infinitely many J into one finite family. Applying `Pairing.Walsh.uniform_local` gives one bound for both directions, every node and coefficients 1 and c. Since the columns are continuous splines, the comparison constants for coefficient and L² norms admit a common bound over this finite family.
* `Walsh.Branching` and `Walsh.Transport` choose a common branching factor and use `Support.paired_of_blocks` to combine subblocks. The result `transport_pairing` permits any two positive dimensions, positive degrees and fixed tie orders. The tree may depend on c. Both the tree and the coupling precede the choice of attenuation parameter.

## Proposition A.1

The two general results `Support.minimax_common_class_indices` and `Support.minimax_rectangles_indices` are in `AHT.Common.Minimax`. General supports use measure-preserving changes of coordinates. Rectangles also admit pointwise affine formulas in the original coordinates. For fixed positive integer orders and tie rules, one pair of bases works for all admissible a. The singular value and approximation constants are chosen after a and before α. They are independent of n.

`Support.ConclusionAt` and `Support.fullClass` specify the final quantifiers. The local perturbation exponent η is d_R/p_R in the lower bound, while the entropy exponent is s.q. The condition η ≥ 0 is independent of the upper bound 4/3 on s.q. At η = 0, smoothness is infinite and only the classical separation term is needed. At positive η the rate is the maximum of three terms using 1/η and s.w. This case uses the local expansion condition and Cai–Low moment matching. `Support.minimax_common_class` and `Support.minimax_rectangles` specialize to η = s.q.

See [support and model conditions](Support.md), [the Sande et al. and Rychkov inputs](Approximation.md) and [the Cai–Low input](LowerBound.md).

## Representatives on the support

In `Support.Pointwise`, `structural_minimum` and `instrument_minimum` express the minimum extension norm for pointwise restrictions as a minimum under Lebesgue almost-everywhere equality. Every domain point must lie in the topological support of the marginal law, which is absolutely continuous with respect to Lebesgue measure on the domain. Each open neighborhood of a domain point then has positive measure in the domain. Continuous extensions equal almost everywhere agree pointwise.

On a measurable envelope containing points outside the support of restricted Lebesgue measure, representatives can differ on null sets. `representative_minimum` constructs a minimum-norm representative by orthogonal projection under almost-everywhere equality. `representative_ae` proves almost-everywhere agreement. `representative_sub` and `representative_le` show that the norm of a difference cannot increase. Restrictions on pointwise values and sup-norm entropy still require verification for the chosen representative.
