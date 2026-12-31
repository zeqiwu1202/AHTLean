# From the paper to the Lean statements

Use the [result index](Results.md) to compare each statement in the [paper](https://arxiv.org/abs/2612.48573) with the corresponding Lean proof. The [assumption guide](Assumptions.md) explains the model and the order of the quantifiers.

## Coverage

| Scope | Guide | Contents |
| --- | --- | --- |
| Sections 2–3 | [Assumptions](Assumptions.md) and [main results](Results.md#main-results) | Identification, instrument choice, separation rates, size and power |
| Appendices A and C | [Detailed arguments](AppendixAC/Arguments.md) | Examples, lower bounds, Proposition A.1 and the regularized restricted fit |
| Appendix B | [Detailed arguments](AppendixB/Arguments.md) | B.1–B.17 and both parts of Theorem 3.2 |
| Sections 4–5 and Appendices D–H | [Applications](Design.md) | Model calculations, sieve construction, test statistics and selected table entries |

The detailed guides follow each proof by topic. Italicized links mark equivalent formulations, including changes of coordinates and normalization. The notes on scope explain the domains of the examples and the conditions on the restricted fit. [Lemma B.17](AppendixB/Arguments.md#lemma-b17-nested-brackets) treats logarithmic entropy using a positive effective exponent.

Lean checks the stated implications. Comparing the statistical model and the quantifiers in the paper with their formal counterparts requires mathematical judgment.

## Lower bounds and the common class

[Theorem 3.1](LowerBound.md) combines three bounds. A.3 uses one-sided Hoeffding for the principal atom count, with loss at most exp(−J/8). In A.5 fix the perturbation before the grid and control the exponential series and total variation. Each prior has two-sided absolute-mean tail ≤2exp(−2J(c_DΔ/32)²).

[Proposition A.1](AppendixAC/Review.md#proposition-a1) uses ten steps. The first three construct the support maps and ring operators. Steps 4–6 reduce local identification to a rank calculation. In [Step 6](../AHT/Common/Pairing/RankSum.lean), maximize the sum of the image dimensions over all subsets. A rank-one variation increases one dimension. For every other subset, a nonzero minor remains nonzero for sufficiently small perturbations.

In Steps 7–8, independent uniform permutations give the conditional laws for the remaining subtrees. The [monomial coefficient norm](../AHT/Common/Pairing/Monomials.lean) and the [joint recursion](../AHT/Common/Pairing/JointRecursion.lean) give a bound uniform in the depth. Steps 9–10 combine these local bounds and verify the projection and approximation conditions on the same class of laws.

## Size, power and regularization

- **B.1–B.4.** The endpoint gives a crossing. Orthogonal blocks determine projection distance. From D²=I+E construct the orthogonal factor and bound D and its inverse. After rotation apply singular value perturbation and the √2 alignment bound.
- **B.7–B.9.** Condition first on membership indicators and then on counts. Use log(j⁺/α) for chi-square tails and the average density to the right of the critical value for narrow bands.
- **B.11–B.12.** Transform an independent uniform variable by two affine pieces. Bound expected maximum error by Cauchy–Schwarz and apply Markov. For each fixed law and truth sum the dimensionwise Berry–Esseen bounds over that law's grid before taking suprema.
- **B.14–B.16.** B.14 and B.15 apply B.7(ii) at t=K before projection. The B.15 terminal width ε=δ²√(n/J)/log n leaves O(δ²/log n). See the [power proof](Power.md) for both widths and the two-sided bound in B.16.
- **C.1.** [Proposition C.1](../AHT/Raw/MixedPenalty.lean#L121-L157) uses a finite positive [mixed volume](../AHT/Raw/MixedVolume.lean#L12-L27). At every selected pair the measurable restricted fit has regularized criterion at most C/n above any competitor. In the size proof, use the null comparator at every omitted pair. The power proof needs feasibility only at the selected pair.

### Matching powers of the sample size

The comparison of rates in Section 3 uses ratios of smoothness to dimension. [Matching](../AHT/Consequences/Matching.lean) uses separate pairs of parameters for the lower bound and the entropy bound. If their ratios agree, the three powers of n coincide term by term. In the limiting case the second and third powers are −1/2 and −1. The [examples](Examples.md) give the separation and entropy arguments for the nine restrictions.

## Finite-sample conventions

### Section 2.3. Instrument selection in quantile regression

Both rules retain the first r instruments. The [unguided rule](../AHT/Guided/Direct/Guarantees.lean) therefore satisfies the same projection bound as the guided rule and has the same uniform size and power guarantees. The [average signal comparison](../AHT/Guided/Average.lean) uses the first J instruments as a feasible choice in the population maximization. This comparison concerns the specified local departures.

For quantile regression, assume X=W, a common ordered basis and nonsingular sample Gram matrices. The [cross matrix and nested column spaces](../AHT/Guided/EqualRange.lean#L42-L90) identify the selected subspace. Equality of the projectors gives an [orthogonal transformation of the instruments](../AHT/Guided/EqualGram.lean#L11-L84). It preserves their inner products, so every candidate has the same objective and statistic in both procedures. A common tie rule, scan and critical values give the [same rejection event](../AHT/Guided/Equal.lean#L15-L41).

### Section 2.4. Mean NPIV

The [mean NPIV statistic](../AHT/Consequences/NPIV.lean) divides the sum over distinct observations by the sample size times the Frobenius norm of the projected covariance matrix. The [test](../AHT/Consequences/Mean.lean) uses the RES grid and Bonferroni critical values on samples with positive normalizers at all selected pairs.

## Published inputs and applications

The [published inputs](Literature.md) enter explicitly. The finite-order branch of Theorem 3.1 uses Cai–Low. Proposition A.1 also uses Sande, Manni and Speleers and Rychkov. The entropy examples use Nickl–Pötscher. Theorem 3.2 and Proposition C.1 use [seven probability inequalities](AppendixB/Review.md#published-inputs).

Sections 2 and 3 also cover identification, fixed-dimensional limits, spherical averages, direction choice and structural distance implications under identification and link conditions. For random features the results cover column formulas, measurability and nesting conditional on weights. Approximation theorems for random features are outside the scope.

Sections 4–5 and Appendices E–H cover [demand models](Design.md), [symmetry](Symmetry.md) and [Engel curves](Engel.md). The applications supply the sample, feasible points, selected dimensions and quadratic reference columns. The formal bounds for Appendices G and H are conditional on the specified numerical inputs. Data preparation, optimization on the original sample and the simulations in Appendix D are outside the Lean proofs.

## Selected proof locations

| Argument | Topic in the paper | Lean source |
| --- | --- | --- |
| Integral baseline for shape restrictions | Shape restrictions | [AHT.Examples.Baseline 13–65](../AHT/Examples/Baseline.lean#L13-L65) |
| Partially linear reduction and block integration | Partial linearity | [AHT.Examples.OtherGeometry 16–42](../AHT/Examples/OtherGeometry.lean#L16-L42) · [AHT.Examples.AdditiveIntegral 94–130](../AHT/Examples/AdditiveIntegral.lean#L94-L130) |
| Piecewise bump and smoothness | Local alternatives | [AHT.LowerBound.Bumps 18–63](../AHT/LowerBound/Bumps.lean#L18-L63) |
| One-sided atom count | Lemma A.3 | [AHT.LowerBound.AtomCount 12–59](../AHT/LowerBound/AtomCount.lean#L12-L59) |
| Grid, exponential series and total variation | Lemma A.5 | [AHT.LowerBound.ThresholdResolution 114–177](../AHT/LowerBound/ThresholdResolution.lean#L114-L177) · [AHT.LowerBound.ThresholdLimit 19–37](../AHT/LowerBound/ThresholdLimit.lean#L19-L37) |
| Prior tails and risk | Lemma A.5 | [AHT.LowerBound.PriorConcentration 100–144](../AHT/LowerBound/PriorConcentration.lean#L100-L144) · [AHT.LowerBound.ThresholdRisk 90–141](../AHT/LowerBound/ThresholdRisk.lean#L90-L141) |
| Endpoint divergence and crossing | Lemma B.1 | [AHT.RES.Crossing 37–154](../AHT/RES/Crossing.lean#L37-L154) |
| Orthogonal blocks and maximum norm | Lemma B.3 | [AHT.UpperBound.Frames 113–149](../AHT/UpperBound/Frames.lean#L113-L149) · [AHT.UpperBound.Frames 152–209](../AHT/UpperBound/Frames.lean#L152-L209) |
| Relative Gram decomposition and spectral bounds | Lemma B.4 | [AHT.Geometry.Relative 30–104](../AHT/Geometry/Relative.lean#L30-L104) · [AHT.Geometry.Root 77–129](../AHT/Geometry/Root.lean#L77-L129) |
| Least singular value perturbation | Lemma B.4 | [AHT.Core.Singular 71–76](../AHT/Core/Singular.lean#L71-L76) · [AHT.Geometry.Deterministic 78–88](../AHT/Geometry/Deterministic.lean#L78-L88) |
| Overlap and alignment | Lemma B.4 | [AHT.Geometry.Polar 98–145](../AHT/Geometry/Polar.lean#L98-L145) |
| Product law conditional on counts | Lemma B.7 | [AHT.UpperBound.PatternAverage 63–125](../AHT/UpperBound/PatternAverage.lean#L63-L125) · [Conditional laws](../scripts/AppendixB.lean) |
| Chi-square quantile bound | Lemma B.8 | [AHT.Size.ChiSquare 95–115](../AHT/Size/ChiSquare.lean#L95-L115) |
| Density integral and band probability | Lemma B.9 | [AHT.Size.ChiSquare 124–136](../AHT/Size/ChiSquare.lean#L124-L136) · [AHT.Size.ChiSquare 171–197](../AHT/Size/ChiSquare.lean#L171-L197) |
| Coupling, recovery and conditional law | Lemma B.11 | [AHT.Size.Auxiliary 75–79](../AHT/Size/Auxiliary.lean#L75-L79) · [AHT.Size.Auxiliary 123–133](../AHT/Size/Auxiliary.lean#L123-L133) · [AHT.Size.Auxiliary 193–209](../AHT/Size/Auxiliary.lean#L193-L209) |
| Expected maximum error and tail | Lemma B.11 | [AHT.Size.Comparison 33–97](../AHT/Size/Comparison.lean#L33-L97) |
| Vector bound, exponents and tails | Lemma B.15 | [AHT.Power.ThresholdBridge 130–179](../AHT/Power/ThresholdBridge.lean#L130-L179) · [AHT.Power.LinearWidth 26–92](../AHT/Power/LinearWidth.lean#L26-L92) |
| Terminal width | Lemma B.15 | [AHT.Power.LinearWidth 93–132](../AHT/Power/LinearWidth.lean#L93-L132) · [AHT.Power.Linear 80–132](../AHT/Power/Linear.lean#L80-L132) |
| Shell ratios and failure probability | Lemma B.15 | [Shell estimates](../AHT/Power/ShellRates.lean) · [Probability over the shells](../AHT/Power/Linear.lean#L19-L60) |
| Terminal comparisons | Lemma B.16 | [Entropy and chain rates](../AHT/Power/TerminalRates.lean) · [Covariance traces](../AHT/Power/FeatureTrace.lean) · [Diagonal expansion](../AHT/Power/OffDiagonal.lean) |
| Projected fit with optimization tolerance | Proposition C.1 | [Projection and sieve bounds](../AHT/Size/Fit.lean#L53-L103) |
