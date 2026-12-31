# Size and power of the adaptive test

[Overview](Review.md) · [Results by number](../Results.md)

[Choosing the grid](#choosing-the-grid) · [Empirical processes and critical values](#empirical-processes-and-critical-values) · [Null approximation](#null-approximation) · [Power against separated alternatives](#power-against-separated-alternatives) · [Theorem 3.2](#theorem-32)

Each step links to the Lean modules that prove it. Italicized links indicate an equivalent formulation, such as a change of coordinates.

## Choosing the grid

The grid depends on the sample. A deterministic upper grid for each law lets us bound the relevant errors uniformly.

### Dimensions and rates

1. When $p_R=\infty$, set $q=0$. Logarithmic entropy allows the effective exponent $q^*=1/(2w)$. Of the two powers $n^{-2w/(4w+1)}$ and $n^{-2w/(2w+1)}$, the first dominates eventually. The rate $\delta$ and the approximation exponent $-3/4$ are unchanged. *[Core.AdaptiveRate](../../AHT/Core/AdaptiveRate.lean) · [Power.SelectedRates](../../AHT/Power/SelectedRates.lean)*

2. The sample follows the n-fold product of a single law. The two dictionaries have dimensions J and K, and the first r instrument functions form the retained block. Statistics at different dimensions can be dependent. [Core.Quantile](../../AHT/Core/Quantile.lean) · [Core.Testing](../../AHT/Core/Testing.lean) · [Raw.System](../../AHT/Raw/System.lean)

3. Search up to n since J_i≥2^i. The last K&lt;n exists eventually by K≤DJ. The next failure gives J≥n/(2D) without monotonicity. The threshold uses log log n and σ>0. *[RES.Scan](../../AHT/RES/Scan.lean) · [RES.Window](../../AHT/RES/Window.lean)*

4. The upper grid contains its crossing by definition. B.4 puts the random grid inside it with probability tending uniformly to one. [RES.Crossing](../../AHT/RES/Crossing.lean) · [RES.Localization](../../AHT/RES/Localization.lean) · [RES.MatrixEvent](../../AHT/RES/MatrixEvent.lean)

### Lemma B.1. The crossing index

1. For β=2a/d_x+2 one sample threshold gives existence, J⁺&lt;n, j⁺≍log n, divergence and the endpoint remainder for every P. [RES.Endpoint](../../AHT/RES/Endpoint.lean)

2. Two-sided K and singular value bounds give the ratio order. At J≍n it diverges uniformly. A point near √n ensures K&lt;n through the first crossing without monotonicity. [RES.Window](../../AHT/RES/Window.lean) · [RES.Crossing](../../AHT/RES/Crossing.lean)

3. Keep (J⁺)^β≥cn/(log n(log log n)²) in the crossing argument. Starting at order √log n gives matching bounds on j⁺. [RES.Crossing](../../AHT/RES/Crossing.lean) · [RES.Endpoint](../../AHT/RES/Endpoint.lean)

4. Before crossing the ratio is strictly below threshold. Doubling multiplies it by at most a constant times 2^(a/d_x+1)√(1+log 2/log J). This controls the upper grid after scaling by log log n. [RES.Window](../../AHT/RES/Window.lean) · [RES.Endpoint](../../AHT/RES/Endpoint.lean)

5. Crossing and log J⁺≍log n give (J⁺)^β log n(log log n)^2≍n. The remaining 1/log log n vanishes. The main proof uses the upper bound. *[RES.Endpoint](../../AHT/RES/Endpoint.lean) · [RES.Crossing](../../AHT/RES/Crossing.lean)*

### Lemma B.2. A lower grid

1. Fix a positive integer b before n, laws and indices. Taking all i&lt;j⁻ equals bounding the maximum on a nonempty finite lower grid. [RES.Buffer](../../AHT/RES/Buffer.lean)

2. Bound the logarithm ratio by one and use the full factor 2^(−(1+a/d_x)b) when choosing the fixed buffer. [RES.Buffer](../../AHT/RES/Buffer.lean) · [RES.Window](../../AHT/RES/Window.lean)

3. The threshold margin 1−ρ₀ is positive. Eventually j⁺>b and the ratio error b/(j⁺−b) vanishes uniformly. [RES.Buffer](../../AHT/RES/Buffer.lean)

### Lemma B.3. Projection distance

1. Synthesis represents transposed row bases. Full row rank means injectivity. Both equalities and the bound with perturbed singular value denominator include J=K. [UpperBound.RowSpace](../../AHT/UpperBound/RowSpace.lean) · [UpperBound.Frames](../../AHT/UpperBound/Frames.lean)

2. Expand the squared difference into P(I−Q)P and (I−P)Q(I−P). Orthogonality gives the larger block norm. Apply the Gram identities. [UpperBound.Frames](../../AHT/UpperBound/Frames.lean)

3. The two J-dimensional Grams come from a square matrix and its transpose. Equal minimum gains and contractive projections cover ties and zero overlap. *[UpperBound.Frames](../../AHT/UpperBound/Frames.lean) · [Core.Singular](../../AHT/Core/Singular.lean)*

4. Invert the perturbed coordinates using full rank. Isometry preserves minimum gain. The residual removes the original term and the inverse contributes the reciprocal singular value. [UpperBound.RowSpace](../../AHT/UpperBound/RowSpace.lean)

### Lemma B.4. Sample matrices

1. For nondecreasing K, admissible indices end at the last K&lt;n. The [`count_monotone`](../../scripts/AppendixB.lean#L61-L83) lemma counts those before stopping. Extending Step 2 preserves selected fits and rejection. *[RES.Scan](../../AHT/RES/Scan.lean) · [RES.Localization](../../AHT/RES/Localization.lean) · [Main.Selected](../../AHT/Main/Selected.lean)*

2. The population square root cancels dictionary whitening. Store Λ transposed. Both ordered off-diagonal sums use denominator nτ(1−τ)√J. [Raw.Transform](../../AHT/Raw/Transform.lean) · [Raw.Whitening](../../AHT/Raw/Whitening.lean) · [Main.Rule](../../AHT/Main/Rule.lean)

3. One event controls four norms, both localization bounds and orthogonal alignment. Given ε choose n before P and i≤j⁺. Adequate encodes the B.2 buffer. [RES.MatrixEvent](../../AHT/RES/MatrixEvent.lean) · [RES.Family](../../AHT/RES/Family.lean)

4. Concentrate three unadjusted Grams and the cross matrix. Whitened second moments equal I. Variances and envelopes are O(J). Embed prefixes isometrically. Sum four tails using ΣJ_i⁻²≤(4/3)J₀⁻² and absorb J log J/n. [Covariance.Center](../../AHT/Covariance/Center.lean) · [Covariance.Simultaneous](../../AHT/Covariance/Simultaneous.lean) · [RES.Union](../../AHT/RES/Union.lean) · [Raw.Pair](../../AHT/Raw/Pair.lean)

### Whitening and alignment

1. The event gives positive definiteness before adjustment. Set L=Ĝ^(1/2)G^(−1/2), N=L⁻¹, D²=L′L=I+E and U=N′D. Then NN′=D⁻² implies orthogonality and N=D⁻¹U′. Bound D and D⁻¹ spectrally. [Geometry.Relative](../../AHT/Geometry/Relative.lean) · [Geometry.Root](../../AHT/Geometry/Root.lean) · [Raw.Regular](../../AHT/Raw/Regular.lean) · [Raw.Adjustment](../../AHT/Raw/Adjustment.lean) · [Raw.Observed](../../AHT/Raw/Observed.lean)

2. Rotations give Dψ⁻¹ S° Db⁻¹ and Db B Dr⁻¹. Contraction of S and isometry of B reduce products to first-order errors. Prefix consistency preserves the retained space. [Geometry.Rotate](../../AHT/Geometry/Rotate.lean) · [Geometry.Deterministic](../../AHT/Geometry/Deterministic.lean)

3. Orthogonal changes preserve singular values. Prove |σ_min(T)−σ_min(S)|≤‖T−S‖ directly. Divide by the population lower bound to obtain O(1/(√J₀ log log n)). [Core.Singular](../../AHT/Core/Singular.lean) · [Geometry.Deterministic](../../AHT/Geometry/Deterministic.lean) · [RES.Localization](../../AHT/RES/Localization.lean)

4. The ρ₀ margins exclude early stopping before j⁻ and force triggering by j⁺. Eventually j⁺≥1. The first trigger equals the filtered count on this event. [RES.Localization](../../AHT/RES/Localization.lean) · [RES.MatrixEvent](../../AHT/RES/MatrixEvent.lean)

5. Rotations preserve row spaces and singular values. Relative error below 1/2 gives the factor two in the B.3 denominator. [Geometry.Rotate](../../AHT/Geometry/Rotate.lean) · [Geometry.Stability](../../AHT/Geometry/Stability.lean)

### Localization of the selected grid

1. With P=V′V, orthogonality splits retained and residual directions. P−A′A+BB′ projects onto range(PB) by full rank, allowing discontinuous singular vector choices. [Geometry.Augmented](../../AHT/Geometry/Augmented.lean) · [Geometry.Selection](../../AHT/Geometry/Selection.lean)

2. Insert P times the sample B between products. Projection and B errors add, giving sample minimum gain ≥c/2. [Geometry.Stability](../../AHT/Geometry/Stability.lean) · [Geometry.Augmented](../../AHT/Geometry/Augmented.lean)

3. Left orthogonal multiplication preserves the kernel of dimension J−r. Trailing right singular vectors span it even at ties. *[Geometry.Selection](../../AHT/Geometry/Selection.lean) · [Geometry.Augmented](../../AHT/Geometry/Augmented.lean)*

4. Apply B.3 to (PB)′ with denominator ≥c/2. The BB′ change is at most twice the B error, giving coefficients 1+2/c and 2+2/c. [Geometry.Stability](../../AHT/Geometry/Stability.lean)

5. Squared minimum gain equals one minus squared projection distance. Distance below one gives invertibility. Positivity of Q′A and square-root uniqueness identify the orthogonal factor. Derive the √2 alignment bound. [Geometry.Polar](../../AHT/Geometry/Polar.lean) · [Geometry.Root](../../AHT/Geometry/Root.lean)

6. Restore D⁻¹ to bound Λ′Q−A′. Expand Λ′Λ−A′A and use ‖Λ′Q‖≤1 plus the error to retain its order. [Geometry.Coefficient](../../AHT/Geometry/Coefficient.lean) · [RES.MatrixEvent](../../AHT/RES/MatrixEvent.lean)

### Lemma B.5. Bounds on the upper grid

1. The abstract bounds require inclusion of the prefix space in the selected space. The dictionary construction establishes this where whitening is defined. *[UpperBound.Bridge](../../AHT/UpperBound/Bridge.lean) · [Raw.Span](../../AHT/Raw/Span.lean)*

2. A′AB=B expresses the whitened prefix through selected instruments. Apply nested projection monotonicity and approximation at K=r. Since r≥bJ only C_W changes to C_W b^(−w). [Raw.Prefix](../../AHT/Raw/Prefix.lean) · [Geometry.Augmented](../../AHT/Geometry/Augmented.lean) · [UpperBound.Bridge](../../AHT/UpperBound/Bridge.lean)

3. The restricted sieve is a nonempty subset of H₀. Take infima of the pointwise separation bounds without assuming attainment. [Core.Model](../../AHT/Core/Model.lean) · [UpperBound.Bridge](../../AHT/UpperBound/Bridge.lean)

### Lemma B.6. Score increments

1. Both dictionaries are W-measurable with identity second moments. Allow every fixed direction in every dimension. The extended marginal L²(X) norm may be infinite. *[UpperBound.MarginalOverlap](../../AHT/UpperBound/MarginalOverlap.lean) · [UpperBound.Threshold](../../AHT/UpperBound/Threshold.lean)*

2. Conditional strip probability ≤Bη controls weighted squares and absolute values by second moments and Cauchy–Schwarz. Split thresholds by order and contract conditional expectations. [UpperBound.Overlap](../../AHT/UpperBound/Overlap.lean) · [UpperBound.Lipschitz](../../AHT/UpperBound/Lipschitz.lean) · [Core.Density](../../AHT/Core/Density.lean)

## Empirical processes and critical values

The scalar inequality in B.7 controls each fixed direction. A finite net gives the corresponding vector bound. Lemmas B.8 and B.9 control the reference quantiles and the effect of a small shift.

### Lemma B.7. Weighted thresholds

1. For q=d_R/p_R distinguish three scalar regimes and two vector regimes. Constants precede P, subclasses, L, weights, n,t,v. Scalar events can depend on fixed v. Vector failure is ≤e^(−t). [UpperBound.WeightedThreshold](../../AHT/UpperBound/WeightedThreshold.lean) · [UpperBound.Depth](../../AHT/UpperBound/Depth.lean) · [UpperBound.VectorRate](../../AHT/UpperBound/VectorRate.lean)

2. Countable approximation and bounded convergence preserve centering. Variance ≤1 and centered envelope 2C_q√L allow Bousquet. Absorb the cross term with 2√(ab)≤a+b, retaining √(t/n)+√L t/n. [UpperBound.ScalarTail](../../AHT/UpperBound/ScalarTail.lean) · [UpperBound.Concentration](../../AHT/UpperBound/Concentration.lean)

3. Symmetrize the full sample before partitioning by absolute weights. Unit second moment gives H≥0. Divide each group by 2^j and apply 2/n. Empty groups contribute zero. [UpperBound.Symmetrization](../../AHT/UpperBound/Symmetrization.lean) · [UpperBound.Dyadic](../../AHT/UpperBound/Dyadic.lean) · [UpperBound.WeightedMean](../../AHT/UpperBound/WeightedMean.lean)

4. For each positive-probability selection pattern the ordered observations including signs have the conditional product law. Condition on counts and sum expectations. Omit null events. The [`tuple_given_count`](../../scripts/AppendixB.lean#L305-L374) lemma covers arbitrary measurable events. *[Core.Selection](../../AHT/Core/Selection.lean) · [UpperBound.PatternAverage](../../AHT/UpperBound/PatternAverage.lean) · [UpperBound.Counts](../../AHT/UpperBound/Counts.lean)*

### Bracketing and expectation bounds

1. Reverse endpoints for negative multipliers. Conditional L¹ width and squared L² width are ≤Bη. For p=1,2 take η=ε^p/(1+B) to ensure strict inequality. One signed bracket suffices for ε>1. *[UpperBound.SignedBracket](../../AHT/UpperBound/SignedBracket.lean) · [UpperBound.ConditionalCell](../../AHT/UpperBound/ConditionalCell.lean) · [UpperBound.Entropy](../../AHT/UpperBound/Entropy.lean)*

2. For q>1 use Han with p=σ=1 and the truncated logarithm at chaining scales. Scaling by √N gives exponent q/(q+1). Absorb constants for N≥1. Independent signs give zero mean. [External.Empirical](../../AHT/External/Empirical.lean) · [UpperBound.CellBound](../../AHT/UpperBound/CellBound.lean)

3. For q≤1 derive the absolute supremum bound from Lemma 2.14.3 at γ=1/(2√N). The integral of ε^(−q) from γ to one equals log(2√N) at q=1 and is ≤1/(1−q) below one. Constants depend on fixed q. [External.Entropy](../../AHT/External/Entropy.lean) · [External.Process](../../AHT/External/Process.lean) · [External.Bracketing](../../AHT/External/Bracketing.lean) · [UpperBound.Han](../../AHT/UpperBound/Han.lean) · [UpperBound.CellAverage](../../AHT/UpperBound/CellAverage.lean)

4. Treat zero counts separately and use log(eN)≤log(en) otherwise. Group zero contributes ≤1. For j≥1 use 4^j&lt;4q(W)² to bound the total by five. [UpperBound.Dyadic](../../AHT/UpperBound/Dyadic.lean) · [UpperBound.Counts](../../AHT/UpperBound/Counts.lean)

### From scalar to vector bounds

1. For q>1 use Jensen with exponent q/(1+q), p_j≤5·4^(−j) and ratio 2^((1−q)/(1+q))&lt;1 to avoid a logarithmic loss. [UpperBound.WeightSums](../../AHT/UpperBound/WeightSums.lean) · [UpperBound.WeightedMean](../../AHT/UpperBound/WeightedMean.lean)

2. Otherwise use Σ2^j√p_j≤√(5(H+1)) with H+1≲log(2L). Retain √log(2L) and at equality also log(en). Infinite smoothness permits exponent 1/2 here. [UpperBound.WeightSums](../../AHT/UpperBound/WeightSums.lean) · [UpperBound.Depth](../../AHT/UpperBound/Depth.lean)

3. Disjoint open balls of radius 1/4 lie in the radius-5/4 ball. The separated-set bound gives ≤5^L points. Approximate normalized directions within 1/2 and handle zero separately. *[UpperBound.Net](../../AHT/UpperBound/Net.lean)*

4. Use s=t+L log 5 for total failure ≤e^(−t). For q&lt;1 absorb √(log(2L)/n) into √((L+t)/n) and retain n^(−1/(1+q)). Keep the critical term at equality. [UpperBound.VectorTail](../../AHT/UpperBound/VectorTail.lean) · [UpperBound.VectorRate](../../AHT/UpperBound/VectorRate.lean)

### Lemma B.8. Reference quantiles

1. Use the generalized inverse of Gamma(J/2,rate=1/2). Divide by j⁺ and maximize over j⁺+1 dimensions. Eventually α&lt;j⁺ and eight suffices. [Size.Reference](../../AHT/Size/Reference.lean) · [Size.Gamma](../../AHT/Size/Gamma.lean)

2. Take x=log(j⁺/α). Positive density gives strict survival monotonicity. The proved chi-square tail and x=O(log log n) bound quantiles by 8√log log n. [Size.StandaloneChernoff](../../AHT/Size/StandaloneChernoff.lean) · [Size.ChiSquare](../../AHT/Size/ChiSquare.lean) · [Size.Grid](../../AHT/Size/Grid.lean)

### Lemma B.9. Shifted tails

1. Assume eventual η≥0 and η√log log n→0. B.2 covers fixed b. Sum from zero through j⁺ with denominator j⁻ and uniform constant 2exp(20). [Size.Reference](../../AHT/Size/Reference.lean)

2. The lower tail at x=1 is ≤e⁻¹, eventually below 1−α/j⁻. Monotonicity gives −2&lt;η_J⁻≤C√log log n. [Size.Grid](../../AHT/Size/Grid.lean) · [Size.StandaloneChernoff](../../AHT/Size/StandaloneChernoff.lean)

3. The Jacobian is √J. The log derivative is −(t+2/√J)/(2(1+t/√J)). Both intervals lie in the support with 1+t/√J≥1/2 eventually. [Size.Gamma](../../AHT/Size/Gamma.lean) · [Size.ChiSquare](../../AHT/Size/ChiSquare.lean)

4. Set L=√log log n. Integrate the survival derivative on [c,c+1/L] to bound density by exp(20)L times the tail at c. Integrate over [c−η,c+η] and sum. [Size.ChiSquare](../../AHT/Size/ChiSquare.lean) · [Size.Grid](../../AHT/Size/Grid.lean)

5. Continuity covers endpoints and η=0. Use width 2η, (j⁺+1)/j⁻→1 and η√log log n→0. [Size.Grid](../../AHT/Size/Grid.lean) · [Size.Reference](../../AHT/Size/Reference.lean)

## Null approximation

The first two comparisons replace the sample matrices and the restricted fit. The last comparison is marginal, so the proof can sum the errors over the grid without assuming independence across dimensions.

### Lemma B.10. Replacing the sample matrices

1. Given C₀ and ε choose M then a uniform N for all P and deterministic φ satisfying the coefficient bound. Only dimensions are maximized inside probability. Random fits need a separate argument. [Size.StandaloneTransfer](../../AHT/Size/StandaloneTransfer.lean)

2. Subtract the diagonal from the squared sum. Dividing by n gives n times the squared mean minus the empirical diagonal even for random D. [Size.Transfer](../../AHT/Size/Transfer.lean) · [Size.Statistics](../../AHT/Size/Statistics.lean)

3. On localization use ‖D‖≤d_J, ‖b̃‖²≤CJ and |ρ|≤1. Sum absolute bounds before taking expectations to handle random D. [Size.Projector](../../AHT/Size/Projector.lean) · [Size.Transfer](../../AHT/Size/Transfer.lean)

4. For fixed φ, n times the expected squared mean equals the row second moment plus (n−1) times the squared population mean. K and C₀² give O(J). *[Size.Empirical](../../AHT/Size/Empirical.lean) · [Size.Transfer](../../AHT/Size/Transfer.lean)*

5. Backward ratios of d_J√J are ≤2^(−(a/d_x+1))≤1/2. Take unconditional expectations of a positive bound and sum to O(1/log log n). [Size.Transfer](../../AHT/Size/Transfer.lean) · [RES.Endpoint](../../AHT/RES/Endpoint.lean)

6. Markov at M/log log n costs C/M plus matrix failure. Choose M before n for uniform tightness. [Size.StandaloneTransfer](../../AHT/Size/StandaloneTransfer.lean)

### Lemma B.11. Comparing restricted fits

1. Step 2 extends to every K&lt;n. Complete selected minimizers on the upper grid without changing sample rejection. Starred quantities have the same marginal law for every witness. Compare positive parts. *[Size.StandaloneFit](../../AHT/Size/StandaloneFit.lean) · [Main.Selected](../../AHT/Main/Selected.lean)*

2. Nested sieves allow one deterministic comparator per P,n in the smallest sieve. Approximate its infimum within k^(−3/4)=O(n^(−1/2)) since k≳n^(2/3). [Size.Comparator](../../AHT/Size/Comparator.lean) · [Size.PrimitiveSize](../../AHT/Size/PrimitiveSize.lean)

3. Independent V_i give U_i\*=p_iV_i or p_i+(1−p_i)V_i. Prove conditional uniformity given W and almost sure recovery at p_i without dividing by zero. Reuse the array across dimensions. [Size.Coupling](../../AHT/Size/Coupling.lean) · [Size.Auxiliary](../../AHT/Size/Auxiliary.lean) · [Size.StandaloneSample](../../AHT/Size/StandaloneSample.lean)

4. Minimization controls the full square. Removing diagonals leaves comparator squared scores minus fitted squared scores. Set the allowed slack L/n to zero here. [Size.Restricted](../../AHT/Size/Restricted.lean) · [Main.Size](../../AHT/Main/Size.lean)

### Coupling and covariance

1. Insert the comparator oracle to obtain a symmetric off-diagonal difference kernel on the same extension. Bound absolute differences before positive parts. [Size.Comparison](../../AHT/Size/Comparison.lean) · [Size.Oracle](../../AHT/Size/Oracle.lean)

2. Whitening and projection give coefficient norms ≤C/√n. The auxiliary score is conditionally centered. Distinct rows give squared selected norm, scaled by (n−1)/(τ(1−τ)√J) to O(J^−1/2). *[Size.Bessel](../../AHT/Size/Bessel.lean) · [Size.PairKernel](../../AHT/Size/PairKernel.lean) · [Size.ProjectedCoupling](../../AHT/Size/ProjectedCoupling.lean)*

3. Subtract the product of the means. The covariance for a shared row equals the first projection variance and is O(1/n). Use symmetry for all four shared positions and independence for disjoint pairs. [Size.Covariance](../../AHT/Size/Covariance.lean) · [Size.PairProducts](../../AHT/Size/PairProducts.lean) · [Size.PairBound](../../AHT/Size/PairBound.lean)

4. Squared mismatch has expectation E|m|≤C/√n. Bound squared product differences by twice the sum of squared differences. Conditional whitening leaves leverage ≤CJ, giving O(J/√n) for either orientation. [Size.Coupling](../../AHT/Size/Coupling.lean) · [Size.PairBound](../../AHT/Size/PairBound.lean)

5. Covariances give O(1/J+1/√n). Bound the squared maximum by a sum and apply Cauchy–Schwarz. The expected maximum is O(√(1/J₀+log n/√n)). Apply Markov. [Size.Oracle](../../AHT/Size/Oracle.lean) · [Size.Comparison](../../AHT/Size/Comparison.lean)

6. Apply B.10 to the common deterministic comparator for each P,n. Relative error O_P((log log n)^−1/4) and the coupling error vanish. [Size.Transfer](../../AHT/Size/Transfer.lean) · [Size.Comparison](../../AHT/Size/Comparison.lean)

### The diagonal terms

1. The quadratic error ≤d_J‖b̃‖²≤CJd_J becomes C√Jd_J after normalization. Control all restricted functions before evaluating the random fit. [Size.Restricted](../../AHT/Size/Restricted.lean) · [Size.Leverage](../../AHT/Size/Leverage.lean)

2. Use ρ²=(1−2τ)ρ+τ(1−τ). Split population and centered parts for a fixed candidate. Differences vanish at τ=1/2. Constants may depend on τ. [Size.Restricted](../../AHT/Size/Restricted.lean) · [Size.ThresholdIdentity](../../AHT/Size/ThresholdIdentity.lean)

3. The supremum of the squared norm times the trace bounds the fourth moment by CJ². Apply Cauchy–Schwarz to the conditional moment and the squared norm of the projected instruments, then divide by √J. [Size.Leverage](../../AHT/Size/Leverage.lean) · [Size.Fit](../../AHT/Size/Fit.lean)

4. In B.7 take L=K,t=J. Then q≤4/3 gives 1/(1+q)≥3/7. Absorb critical logarithms and J^(3/2)/n using J≤C√n. The exponential sum vanishes. [Size.ThresholdGrid](../../AHT/Size/ThresholdGrid.lean) · [Size.ThresholdRate](../../AHT/Size/ThresholdRate.lean)

5. Transfer comparator and fit to the population on one deviation event. Use ‖Λ‖≤1+d_J, minimization and comparator smallness to get O(n^−3/7+√(J/n)). [Size.Restricted](../../AHT/Size/Restricted.lean) · [Size.Fit](../../AHT/Size/Fit.lean)

### Uniform bounds on the comparison error

1. B.5 and Bessel give d_J times the fitted moment norm. Absorb it for d_J≤c_W/2 and retain J^(−w). Derive smoothness from primitive conditions. [Size.FamilyGeometry](../../AHT/Size/FamilyGeometry.lean) · [Size.Restricted](../../AHT/Size/Restricted.lean) · [Main.Size](../../AHT/Main/Size.lean)

2. The bounded weight ‖Ab̃‖²/J has mean one and L² norm between one and a constant. Normalize for scalar B.7 with deterministic A. [Size.ThresholdWeight](../../AHT/Size/ThresholdWeight.lean) · [Size.ThresholdTail](../../AHT/Size/ThresholdTail.lean)

3. Take t=J and (1+J)/n≤2√(J/n). Restoring the weight and comparing two sieve members costs 2√J. The tail sum vanishes. [Size.ThresholdRate](../../AHT/Size/ThresholdRate.lean) · [Size.ThresholdGrid](../../AHT/Size/ThresholdGrid.lean)

4. Use √J n^(−3/7)≤Cn^(−5/28), J/√n≲√Jd_J≲1/log log n and J^(1/2−w)≤J₀^(1/2−w). Each is negligible for the positive part. [Size.DiagonalRate](../../AHT/Size/DiagonalRate.lean) · [Size.StandaloneFit](../../AHT/Size/StandaloneFit.lean)

### Lemma B.12. Marginal approximation

1. For T₀=H₀ index true functions by zero moments. Take sup_t per dimension and sum before the outer suprema over witnesses and laws under the original sample distribution. [Size.StandaloneSupremum](../../AHT/Size/StandaloneSupremum.lean) · [Size.StandaloneMarginal](../../AHT/Size/StandaloneMarginal.lean)

2. Fix P, a true h and a pair in its upper grid. Constants are uniform in all three. Conditional score variance τ(1−τ) gives a centered isotropic vector with second moment J and fourth moment ≤CKJ. [Size.DesignMoments](../../AHT/Size/DesignMoments.lean) · [Size.Moments](../../AHT/Size/Moments.lean)

3. Identical and reversed edges give variance 2(n−1)/n. Compare successively with N(0,σ_n²), N(0,2) and (χ²_J−J)/√J. [Size.Expansion](../../AHT/Size/Expansion.lean) · [Size.Marginal](../../AHT/Size/Marginal.lean)

4. The degenerate bounded kernel has unit variance after scaling. Directional fourth moments are ≤CK‖u‖⁴. Conditioning gives CK²J for one edge, CKJ for adjacent squared edges and J for a cycle. [Size.DeJong](../../AHT/Size/DeJong.lean) · [Size.Contraction](../../AHT/Size/Contraction.lean) · [Size.Moments](../../AHT/Size/Moments.lean)

5. A leaf has zero conditional expectation. Four edges with minimum degree two have at most four vertices. [Size.Graph](../../AHT/Size/Graph.lean) · [Size.Leaf](../../AHT/Size/Leaf.lean) · [Size.Resampling](../../AHT/Size/Resampling.lean)

### Fourth moments

1. Disjoint double edges have 3×6×16=288 placements and expectation J². Normalizing by C(n,4)/(n⁴J²) gives discrepancy 12(n−1)(4n−6)/n³ from 3σ_n⁴. *[Size.Graph](../../AHT/Size/Graph.lean) · [Size.Expansion](../../AHT/Size/Expansion.lean)*

2. Four-cycles have 3×24×16=1152 placements. Integrating opposite vertices gives expectation J and contribution ≤48/J. *[Size.Shapes](../../AHT/Size/Shapes.lean) · [Size.Expansion](../../AHT/Size/Expansion.lean)*

3. Bound the cubic moment by Cauchy–Schwarz using the second and fourth moments. Treat doubled neighbors and a triangle with a repeated edge on three vertices. [Size.Products](../../AHT/Size/Products.lean) · [Size.Shapes](../../AHT/Size/Shapes.lean) · [Size.Contraction](../../AHT/Size/Contraction.lean)

4. Subtract 3σ_n⁴ and divide by σ_n⁴, bounded below for n≥4. Döbler at order two gives 12√|fourth moment−3|+38/√n. Take roots separately. [Size.DeJong](../../AHT/Size/DeJong.lean) · [Size.Marginal](../../AHT/Size/Marginal.lean)

### Summing over the grid

1. Apply the mean value theorem in the scale, bounded away from zero. Bounded |uΦ′(u)| gives uniform CDF error O(1/n). *[Size.Normal](../../AHT/Size/Normal.lean) · [Size.Marginal](../../AHT/Size/Marginal.lean)*

2. MGF uniqueness represents χ²_J as a sum of independent Gamma-defined χ²₁ variables. Mean one, variance two and finite third absolute moment give CJ^−1/2 by iid Berry–Esseen. *[External.ChiSquare](../../AHT/External/ChiSquare.lean) · [Size.ChiSum](../../AHT/Size/ChiSum.lean) · [Size.Normal](../../AHT/Size/Normal.lean)*

3. Take sup_t within each dimension. With K≍J and J&lt;n all four terms are ≤CJ^−1/2. Sum to CJ₀^−1/2 on each law's grid before taking suprema over h,P. Include empty witness sets. *[Size.StandaloneSupremum](../../AHT/Size/StandaloneSupremum.lean) · [Size.StandaloneMarginal](../../AHT/Size/StandaloneMarginal.lean)*

## Power against separated alternatives

Lemma B.13 chooses a dimension with a large projected signal. Lemma B.14 compares that signal with the linear and quadratic terms bounded in B.15 and B.16.

### Lemma B.13. Selecting a dimension

1. The target exists eventually. Grid and signal constants precede M. Critical values are controlled over all P. The scale constants are 1/2 and one, allowing each fixed logarithmic power. [UpperBound.SelectedPair](../../AHT/UpperBound/SelectedPair.lean) · [RES.Selected](../../AHT/RES/Selected.lean)

2. All three rate components decrease polynomially. The target exceeds the start and is ≤(n/√log log n)^(2/(4w+1)). The lower comparison uses all three terms. [RES.Selected](../../AHT/RES/Selected.lean) · [Core.AdaptiveRate](../../AHT/Core/AdaptiveRate.lean)

3. For every ε>0 bound J⁺ between n^(1/β−ε) and n^(1/β+ε) uniformly. Use 2/(4w+1)&lt;1/β to place the chosen pair below the buffered crossing. [RES.Selected](../../AHT/RES/Selected.lean) · [RES.Critical](../../AHT/RES/Critical.lean)

4. The strict inequalities 2(a/d_x+1)/(4w+1)&lt;1/2 and 4/(4w+1)&lt;1 absorb logarithmic powers. They require w>3/4+a/d_x. [RES.SelectedRates](../../AHT/RES/SelectedRates.lean) · [Power.SelectedRates](../../AHT/Power/SelectedRates.lean)

5. Bessel and B.5 yield selected signal ≥(M−C)δ since J^(−w)≤δ. The first rate term gives nδ^(2+1/(2w))≥√log log n. [UpperBound.SelectedPair](../../AHT/UpperBound/SelectedPair.lean) · [Power.Geometry](../../AHT/Power/Geometry.lean)

### Lemma B.14. A lower bound for every feasible fit

1. Fix 1/16 and M₀ before M≥M₀ and the tolerance. Eventually each alternative admits one event covering all candidates, hence the random fit. [Power.FeasibleLower](../../AHT/Power/FeasibleLower.lean) · [Raw.Fluctuations](../../AHT/Raw/Fluctuations.lean)

2. Apply B.7(ii) at t=K. Keep the maximum of the scalar threshold rate and √(J/n) for both vectors on an event of failure probability at most n^(−4). Then compare with δ. [Power.VectorBudget](../../AHT/Power/VectorBudget.lean) · [Power.SelectedModel](../../AHT/Power/SelectedModel.lean)

3. For p_R/d_R≤w, including equality, nδ^(2+1/w)≥1 gives J/n≲δ². Dominate deviations before squaring. Diagonal loss C√J relative to signal is O((M−C)^−2). [Power.FeasibleAlgebra](../../AHT/Power/FeasibleAlgebra.lean) · [Power.OracleUniform](../../AHT/Power/OracleUniform.lean)

4. For p_R/d_R>w all exponents exceed w/(2w+1). Choose max{2+q,2+v/2}&lt;u&lt;2+v for δ≤n^(−1/u). Then nδ²/J→0, motivating the off-diagonal expansion. *[Core.AdaptiveRate](../../AHT/Core/AdaptiveRate.lean)*

### Expanding the statistic

1. Center at a fixed candidate. Linear multiplicity 2(n−1) and constant multiplicity n(n−1) give factor (n−1)/(τ(1−τ)√J). Keep the ordered degenerate sum. [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean) · [Power.Oracle](../../AHT/Power/Oracle.lean)

2. Twice the B.15 quarter leaves half the squared signal. Absorb the B.16 negative part uniformly using signal ≥(M−C)δ. [Power.OracleUniform](../../AHT/Power/OracleUniform.lean) · [Power.AdaptiveCanonical](../../AHT/Power/AdaptiveCanonical.lean)

3. Intersect B.4 and B.7. The full bridge bounds empirical coefficients by c_W⁻¹‖μ°‖+C(J^−w+√(J/n)+δ), accounting for unprojected directions. [Power.FeasibleAlgebra](../../AHT/Power/FeasibleAlgebra.lean) · [Power.Geometry](../../AHT/Power/Geometry.lean)

4. The diagonal costs Cd_J√J. Also (J/n)d_J n/√J=d_J√J. Bound cross terms by sums of squares. [Power.Transfer](../../AHT/Power/Transfer.lean) · [Power.FeasibleAlgebra](../../AHT/Power/FeasibleAlgebra.lean)

5. Use d_J√J=o(1) and d_J J/(nδ²)≤C d_J√J/√log log n. Remaining relative errors are ≤C d_J(1+(M−C)^−2), allowing a lower constant independent of M. [Power.FeasibleLower](../../AHT/Power/FeasibleLower.lean) · [Power.SelectedRates](../../AHT/Power/SelectedRates.lean)

### Lemma B.17. Nested brackets

1. **Entropy condition.** At infinite smoothness the entropy can still grow logarithmically. The proof uses the positive effective exponent introduced at the start of Appendix B. The bound on the enlarged endpoints is given by [`B17_bounded`](../../scripts/AppendixB.lean#L140-L175). [Power.BracketEntropy](../../AHT/Power/BracketEntropy.lean) · [Power.SelectedRates](../../AHT/Power/SelectedRates.lean)

2. Fix one label per function per level independently of the sample. Realized histories partition the class into nonempty fibers. Removing the last label determines the parent. [Power.NestedBrackets](../../AHT/Power/NestedBrackets.lean)

3. Finite maxima of lower endpoints and minima of upper endpoints preserve measurability, order, nesting and width. Representatives bound endpoints within one of the common envelope. [Power.NestedBrackets](../../AHT/Power/NestedBrackets.lean)

4. Node counts are bounded by products of label counts. Sum 2^(jq) up to k using factor 2^q/(2^q−1), uniformly in J_R,k for fixed q>0. [Power.BracketEntropy](../../AHT/Power/BracketEntropy.lean)

5. Take η_k≤ε&lt;2η_k. Ancestors cover fine endpoints and singleton brackets cover coarse endpoints. Including repeats gives (2k+1)|T_k| labels. Countability preserves pointwise measurability. *[Power.BracketEntropy](../../AHT/Power/BracketEntropy.lean)*

### Lemma B.15. The linear term

1. For p_R/d_R>w, B.13 and separation ensure a positive denominator at large M. Exclude existence of a ratio >1/4 to obtain the simultaneous bound. [Raw.Fluctuations](../../AHT/Raw/Fluctuations.lean) · [Power.ThresholdBridge](../../AHT/Power/ThresholdBridge.lean)

2. Pull the direction back by A′. Apply the K-dimensional scalar inequality and keep the log n factor in the linear tail coefficient. [Power.ThresholdBridge](../../AHT/Power/ThresholdBridge.lean) · [Power.LinearWidth](../../AHT/Power/LinearWidth.lean) · [Power.Directional](../../AHT/Power/Directional.lean)

3. Choose one deterministic representative per nonempty shell node. Children belong to their parent. Conditional density and projection contraction bound moment differences by Bη. Choices may depend on P. [Power.Moment](../../AHT/Power/Moment.lean) · [Power.Chain](../../AHT/Power/Chain.lean)

4. Change directions only. Let ℓ\* be the first level below R/(8(1+B)). Stop at ε/2≤R2^(−L−3)&lt;ε and telescope finitely. [Power.Chain](../../AHT/Power/Chain.lean)

5. Apply B.7(ii) in K dimensions at t=K. Since K≥J≥4log n the tail is ≤n⁻⁴. For q&lt;1 use n^(−1/(1+q))≤1/√n. At q=1 absorb logs by polynomial growth. For q>1 use δ=n^(−1/(2+q)) and ratio ≤n^(−1/((1+q)(2+q))). *[Power.LinearWindow](../../AHT/Power/LinearWindow.lean) · [Power.LinearWidth](../../AHT/Power/LinearWidth.lean) · [Power.ThresholdBridge](../../AHT/Power/ThresholdBridge.lean) · [Power.Fluctuation](../../AHT/Power/Fluctuation.lean)*

### Chaining over directions

1. A′ isometry and Cauchy–Schwarz give Cδ²/log n for ε=δ²/(√(J/n)log n). Verify ε≤δ/log n, log(1/ε)≤2log n and ε/2≤R2^(−L−3)&lt;ε. [Power.Linear](../../AHT/Power/Linear.lean) · [Power.LinearWidth](../../AHT/Power/LinearWidth.lean) · [Power.LinearWindow](../../AHT/Power/LinearWindow.lean) · [Power.ThresholdBridge](../../AHT/Power/ThresholdBridge.lean)

2. On a nonempty shell R&lt;2 gives ℓ\*≥1 and η_{ℓ\*}>R/(16(1+B)). Count increments by children since parents are unique. [Power.Chain](../../AHT/Power/Chain.lean) · [Power.Moment](../../AHT/Power/Moment.lean)

3. Fix directions before sampling. Subtracting log node counts leaves u+2ℓ with Σe^(−2ℓ)&lt;2. The simultaneous event permits directions depending on φ. [Power.ChainProbability](../../AHT/Power/ChainProbability.lean)

4. The first series starts with its dominant term since 1−q/2>0. For the second, use the first term, 1+log(R/ε), or ε^(1−q) according to the sign of 1−q. [Power.ChainSums](../../AHT/Power/ChainSums.lean)

5. Sum the enlarged direction bounds along the chain, including the log n factor and the contribution Cδ²/log n from B.7(ii). [Power.ChainSums](../../AHT/Power/ChainSums.lean) · [Power.Relative](../../AHT/Power/Relative.lean) · [Power.LinearWidth](../../AHT/Power/LinearWidth.lean) · [Power.ShellRates](../../AHT/Power/ShellRates.lean)

6. For m=M−C the leading ratio is at most Cm^(−1−q/2). Use n⁻¹≤δ^(2+q) to bound log n/(√nδ) by δ^(q/2)log n. [Power.LinearBudget](../../AHT/Power/LinearBudget.lean) · [Power.ShellRates](../../AHT/Power/ShellRates.lean)

### Summing over shells

1. For q&lt;1 use the positive geometric exponent 1−q. The scaled term is bounded by C√Jδ log n and vanishes for fixed m. [Power.LinearEnvelope](../../AHT/Power/LinearEnvelope.lean) · [Power.ShellRates](../../AHT/Power/ShellRates.lean)

2. For q≥1 use ε≥δ² and keep the logarithm at q=1. The bound with δ^(2−q−v/2)(log n)² vanishes because q&lt;v&lt;4/3. [Power.LinearWidth](../../AHT/Power/LinearWidth.lean) · [Power.ShellRates](../../AHT/Power/ShellRates.lean)

3. On each shell ‖μ°‖²>R²/4. Choose M for a leading ratio below 1/8 then n for remainder ≤1/8. Equivalently bound the numerator by R²/16. [Power.Relative](../../AHT/Power/Relative.lean) · [Power.LinearCriterion](../../AHT/Power/LinearCriterion.lean)

4. Take u=4log n and sum 2e^(−u)+n^(−4) over at most (2+1/log 2)log n shells. This probability tends to zero uniformly. [Power.Linear](../../AHT/Power/Linear.lean) · [Power.AdaptiveLinear](../../AHT/Power/AdaptiveLinear.lean)

### Lemma B.16. The quadratic term

1. Control max(−U,0) for any ζ>0 and failure tolerance. Eventually one event covers the sieve per alternative and fixed M. Separate q≥1 from q&lt;1. [Raw.Fluctuations](../../AHT/Raw/Fluctuations.lean) · [Power.AdaptiveCanonical](../../AHT/Power/AdaptiveCanonical.lean)

2. For 1≤q&lt;v&lt;4/3 choose dyadic η≤w&lt;2η with w=(nδ²/(J log n))². Use exponent 2(v−q). [Power.PaperWidths](../../AHT/Power/PaperWidths.lean) · [Power.CanonicalGrid](../../AHT/Power/CanonicalGrid.lean)

3. Write U as the normalized squared sum minus the empirical second moment, scaled by τ(1−τ)√J. Subtract the diagonal difference. Endpoints need not satisfy the null. [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean) · [Power.Rough](../../AHT/Power/Rough.lean)

4. Bound the absolute difference of squared norms by their sum times the norm of the difference. After dividing by √J control both on one event without independence. [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean)

5. Apply B.7(i) to Aᵀv on the enlarged class. Use √t≤1+t and integrate the tail beyond a+bt for expectation ≤a+b. Use the triangle inequality for differences, divide sums by √n and retain logs at q=1. [Power.LocalScalar](../../AHT/Power/LocalScalar.lean) · [Power.DictionaryTail](../../AHT/Power/DictionaryTail.lean) · [Power.Expanded](../../AHT/Power/Expanded.lean)

### Block bounds

1. Centering reduces variance. Relax Cη to a strict 2Cη for countable approximation by dominated convergence. Bousquet gives √(ηt) and √(J/n)t. [Power.LocalGap](../../AHT/Power/LocalGap.lean) · [Power.IncrementVariance](../../AHT/Power/IncrementVariance.lean)

2. Both block count and length are ≤⌈√J⌉. Nets have ≤5^⌈√J⌉ points. Zero extension preserves norms. Summing squares costs O(J^(1/4)). [Power.Blocks](../../AHT/Power/Blocks.lean)

3. Take t=(2log 5+1)√J for exponentially small failure over nets and blocks. Obtain √(Jη), J^(1/4) times the mean term and J^(5/4)/√n. [Power.CanonicalDirections](../../AHT/Power/CanonicalDirections.lean) · [Power.CanonicalFailure](../../AHT/Power/CanonicalFailure.lean) · [Power.Blocks](../../AHT/Power/Blocks.lean)

4. The first relative term is O(1/log n). The remaining exponents (2+q+q²)/(2(1+q))−3v/4 and 1+3q/2−7v/4 are positive even at q=1. [Power.PaperCritical](../../AHT/Power/PaperCritical.lean) · [Power.CanonicalMargins](../../AHT/Power/CanonicalMargins.lean) · [Power.CanonicalError](../../AHT/Power/CanonicalError.lean)

5. Use B.7(ii) with L=t=K on the enlarged class and contract through A. From J&lt;K≤DJ, J²/n→0 and polynomial growth obtain O_P(√J), including q=1. [Power.DictionaryTail](../../AHT/Power/DictionaryTail.lean) · [Power.CanonicalDirections](../../AHT/Power/CanonicalDirections.lean) · [Power.PaperDirections](../../AHT/Power/PaperDirections.lean)

6. The sum of norms divided by √J is O_P(1). Multiply by the local increment bound. Control the diagonal separately. [Power.Rough](../../AHT/Power/Rough.lean) · [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean)

### Bounds at the bracket endpoints

1. The endpoint kernel is symmetric and degenerate. Covariance ≤I and norms ≤C√J yield envelope O(√J), both second moments O(1) and bilinear norm O(1/√J). [Power.KernelTails](../../AHT/Power/KernelTails.lean) · [Power.GineNickl](../../AHT/Power/GineNickl.lean)

2. Apply Giné–Nickl to H and −H for unordered sums, then scale by 2/n. Coefficients have orders 1, J^−1/2, n^−1/2 and √J/n with failure ≤2e^(1−t). An operator upper bound suffices. *[External.Canonical](../../AHT/External/Canonical.lean) · [Power.KernelTails](../../AHT/Power/KernelTails.lean)*

3. The two-sided comparison for η^(−q)/(nδ²/√J)² has order (log n)^(2q)δ^(2q(1+q)−(1+2q)v). The exponent is at least (1+2q)(4/3−v)>0. [Power.TerminalRates](../../AHT/Power/TerminalRates.lean) · [Power.CanonicalError](../../AHT/Power/CanonicalError.lean)

4. For entropy constant D take t=(D+1)η^(−q)→∞. Since t=o(J) and J²/n→0 the last three terms are negligible relative to √t. [Power.Rough](../../AHT/Power/Rough.lean) · [Power.CanonicalFailure](../../AHT/Power/CanonicalFailure.lean) · [Power.CanonicalLimits](../../AHT/Power/CanonicalLimits.lean)

### Counting observations in strips

1. Since nη/(nδ²/√J)²≍n/(J(log n)²)→∞, η^(−q)=o(nη). With p=ED²=ED≤Bη prove the one-sided Bernstein bound exp(−nη²/[2(p+η/3)]) including p=0. Take c=1/[2(B+1/3)]. [Power.Bernoulli](../../AHT/Power/Bernoulli.lean) · [Power.TerminalBands](../../AHT/Power/TerminalBands.lean)

2. Use one indicator per node. The union probability is ≤exp(Cη^(−q)−cnη)→0, avoiding a union over individual functions. [Power.TerminalBands](../../AHT/Power/TerminalBands.lean)

3. Expand the square around the lower endpoint. Apply the pointwise gap bound to the cross term and D²=D to the squared increment. The normalized diagonal error is O(√Jη). [Power.Terminal](../../AHT/Power/Terminal.lean) · [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean)

4. The rough case bounds sup|U| uniformly over the sieve. Apply −U≤|U| for the one-sided statement. The absolute bound is available as [`rough_absolute_vanish`](../../AHT/Power/AdaptiveCanonical.lean#L43). [Power.Rough](../../AHT/Power/Rough.lean) · [Power.CanonicalUniform](../../AHT/Power/CanonicalUniform.lean) · [Power.AdaptiveCanonical](../../AHT/Power/AdaptiveCanonical.lean)

### Smooth classes and the terminal error

1. For 0&lt;q&lt;min(1,v) take dyadic η≤w&lt;2η with w=√(n/J)δ²/log n. The relative terminal error from η√(n log n) is O(1/√log n). [Power.PaperWidths](../../AHT/Power/PaperWidths.lean) · [Power.CanonicalGrid](../../AHT/Power/CanonicalGrid.lean)

2. Swapping indices equates both cross terms. Each constant mean difference occurs n−1 times. Bound the quadratic part below. The leave-one-out sum omits the row defining its direction. [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean)

3. Lift J-directions by Aᵀ. For q&lt;1 apply B.7(i) at t=3log n on the enlarged class. Scaling by n covers √(n log(2K)) and √K log n. [Power.DictionaryTail](../../AHT/Power/DictionaryTail.lean) · [Power.PaperDirections](../../AHT/Power/PaperDirections.lean)

4. Split off Zᵢ under the product law. Countable approximation gives measurability. Apply B.7(i) with n−1 observations at fixed Zᵢ, treating zero directions separately. Integrate and sum over i. [Power.ConditionalLeave](../../AHT/Power/ConditionalLeave.lean) · [Power.Smooth](../../AHT/Power/Smooth.lean)

5. Take a union over J coordinates and multiply their maximum by √J. Including n omitted-row directions costs ≤(J+n)exp(−3log n). Evaluate at the terminal lower endpoints. [Power.CanonicalBounds](../../AHT/Power/CanonicalBounds.lean) · [Power.Smooth](../../AHT/Power/Smooth.lean) · [Power.CanonicalFailure](../../AHT/Power/CanonicalFailure.lean)

6. Strip means are ≤Bη and count tails ≤exp(−cnη). Compare η^(−q) with nη at the smooth terminal width. [Power.TerminalBands](../../AHT/Power/TerminalBands.lean) · [Power.Bernoulli](../../AHT/Power/Bernoulli.lean)

### The terminal rate

1. The entropy ratio η^(−q)/J is bounded by C(log n)^q δ^((1−q/2)(v−q)). Divide by nη/J→∞ for the count comparison. [Power.TerminalRates](../../AHT/Power/TerminalRates.lean) · [Power.CanonicalFailure](../../AHT/Power/CanonicalFailure.lean)

2. Combine strip counts, √J and the omitted-row bound. Use O(η) mean differences with the vector norm. Scaling by 2/(nτ(1−τ)√J) gives O(η(√(n log n)+√J log n)). [Power.Terminal](../../AHT/Power/Terminal.lean) · [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean)

3. Dropping the nonnegative square leaves a lower bound −C(nJη+nη²), or −C(√Jη+η²/√J) after normalization. This controls only the negative part. [Power.OffDiagonal](../../AHT/Power/OffDiagonal.lean) · [Power.Terminal](../../AHT/Power/Terminal.lean)

4. Since √J log n=o(√(n log n)), terminal loss is ≤Cη√(n log n), at most C/√log n times the target. [Power.PaperCritical](../../AHT/Power/PaperCritical.lean) · [Power.CanonicalError](../../AHT/Power/CanonicalError.lean)

### Increments along the bracket tree

1. Ordered parent and child endpoints differ by ≤η=2η_k. Expand into two cross terms and a squared increment. Centering gives a symmetric conditionally degenerate kernel. [Power.GineNickl](../../AHT/Power/GineNickl.lean) · [Power.IncrementVariance](../../AHT/Power/IncrementVariance.lean)

2. Expand both mixed products and the product of two increments. Their second moments are traces of covariance products, bounded by CJη, CJη and CJη². Use η≤1 before normalization. [Power.FeatureTrace](../../AHT/Power/FeatureTrace.lean) · [Power.IncrementVariance](../../AHT/Power/IncrementVariance.lean) · [Power.KernelTails](../../AHT/Power/KernelTails.lean)

3. Cauchy–Schwarz on both sides yields operator bound C√(η/J). Conditional second moments and envelope remain ≤C and ≤C√J without a √η gain. [Power.KernelTails](../../AHT/Power/KernelTails.lean)

4. The two-sided tail 2e^(1−u) controls √(ηu), √η u/√J, u^(3/2)/√n and √J u²/n. Keep factor 2/n for unordered sums. *[External.Canonical](../../AHT/External/Canonical.lean) · [Power.EdgeRates](../../AHT/Power/EdgeRates.lean)*

5. Count one increment per child. Fix x≥1 and t_k=C₁x(1+η_k^(−q)). The maximum t=o(J) and Jt/n=o(1) absorb terms two and four. Sum failure bounds over levels. [Power.EndpointChain](../../AHT/Power/EndpointChain.lean) · [Power.EdgeRates](../../AHT/Power/EdgeRates.lean)

6. With η=2η_k the powers are (1−q)/2 and −3q/2. The first series converges and the second is controlled by its last term for fixed 0&lt;q&lt;1. [Power.EdgeRates](../../AHT/Power/EdgeRates.lean)

### The two-sided bound

1. Equal and reversed edges give 2(n−1)/(nτ²(1−τ)²J). Directional variance ≤1 bounds the squared trace sum by J. Markov over ≤exp(C) initial endpoints costs C/x². [Power.QuadraticVariance](../../AHT/Power/QuadraticVariance.lean) · [Power.Canonical](../../AHT/Power/Canonical.lean)

2. Fix x for the failure tolerance before choosing n. Telescoping gives O_P(1+η^(−3q/2)/√n) with x independent of n. *[Power.EndpointChain](../../AHT/Power/EndpointChain.lean) · [Power.CanonicalLimits](../../AHT/Power/CanonicalLimits.lean)*

3. Retain (log n)^(3q/2) in the terminal chain ratio. The exponent 1+3q²/4−v(2+3q)/4=(3q−2)²/12+(4/3−v)(2+3q)/4 is positive. [Power.TerminalRates](../../AHT/Power/TerminalRates.lean) · [Power.CanonicalLimits](../../AHT/Power/CanonicalLimits.lean)

4. Since nδ²/√J≳√log log n the O_P(1) term is negligible. The smooth branch controls the negative part and the rough branch the absolute value uniformly over changing laws. [Power.AdaptiveCanonical](../../AHT/Power/AdaptiveCanonical.lean) · [Raw.Fluctuations](../../AHT/Raw/Fluctuations.lean)

## Theorem 3.2

The [probability statement](../../AHT/Statements.lean#L60-L74) uses the same multiplier for power and risk. The [equivalence proof](../../AHT/Statements.lean#L76-L96) connects it to the bounds in the library.

### Controlling size

1. Choose one zero-moment witness per null law. Rejection is independent of this choice. Handle an empty null separately. [Main.Null](../../AHT/Main/Null.lean) · [Main.Size](../../AHT/Main/Size.lean)

2. Use error (log log n)^(−3/4). The selected count lies in [j⁻,j⁺]. All indices through j⁺ qualify eventually, excluding later selection by cardinality. The lower count bounds critical values below. *[Size.Rejection](../../AHT/Size/Rejection.lean) · [RES.Localization](../../AHT/RES/Localization.lean)*

3. Marginal equality and a union bound suffice. The B.12 sum vanishes, the width times √log log n vanishes, α(j⁺+1)/j⁻→α and exceptional probabilities vanish uniformly. [Size.Rejection](../../AHT/Size/Rejection.lean) · [Main.Size](../../AHT/Main/Size.lean)

### Power and risk

1. Use separation Mδ_n/c_W. The projection constants are independent of M,n,P. One deterministic pair selected with high probability suffices. [Main.Power](../../AHT/Main/Power.lean) · [Power.SelectedModel](../../AHT/Power/SelectedModel.lean)

2. Choose M for (1/16)(M−C)²/2>8 before n. Intersect both events and evaluate the selected fit. Use M/c_W for both power and risk. *[Main.Power](../../AHT/Main/Power.lean) · [Main.ConditionalMoment](../../AHT/Main/ConditionalMoment.lean)*
