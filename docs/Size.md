# Size in Appendix B

For each n, `NullData.size_of_sieves` takes the supremum of the rejection probability over null laws on the original i.i.d. sample. It bounds the limsup of these suprema by α. The result `Scan.adaptive_size` connects observable rows to `AHT.Adaptive.test`.

`AHT.Size` covers the null statistic, its marginal distributions and the scan over dimensions.

| Paper | Lean declarations | Hypotheses and conclusions |
|---|---|---|
| B.8 | `Scan.bonferroni_chisquare_quantile_bound`, `Grid.quantile_bound` | Deterministic rates in `Grid.Growth` and the Laurent–Massart upper tail give an eventual bound on the full grid with constant 8. |
| B.9 | `Scan.augmented_bonferroni_shifted_max_anti`, `Grid.band_sum`, `Grid.anti_concentration` | With `Grid.Buffer` and a rate for the nonnegative window, the constant is 2 exp(20). The sum of the probabilities over the grid tends to zero. |
| Theorem 3.2(i), final step | `Experiment.reject_subset`, `Experiment.marginal_tail`, `Experiment.finite_size`, `size_along`, `size_uniform` | `Inputs` specifies grid growth, the buffer, localization, equality in law under the coupling, comparison of restricted fits and marginal approximations. The null law and sample space may vary with n. The supremum over laws precedes the limsup. |

`ChiSquare` describes the normalized chi-square law by s = √J, a log-density constant k, a survival function, an upper quantile and their defining properties. The survival function has derivative equal to the negative density on the open support. `GammaLaw.canonical` constructs this law from mathlib's Gamma(J/2, rate = 1/2) using the fundamental theorem of calculus and the intermediate value theorem. `GammaLaw.tail_probability` and `GammaLaw.band_eq` express standardized upper tails and closed bands in terms of the survival function. `GammaLaw.laurent_massart` standardizes the two tail bounds. The two fields of `LaurentMassart` correspond to the upper tail and the lower tail at x = 1 in Laurent and Massart (2000), Lemma 1, p. 1325. For the quantile bound, set x = log(1/a). The positive density makes the survival function strictly decreasing, so equality in the tail bound is allowed. B.9 averages the density over an interval of length 1/L to the right of the critical value, then integrates over a band extending η on each side.

`Experiment.selected` permits any selected subset satisfying i < jhat, including an additional filter K < n. Observations on the extended space are inputs. The final step only needs equality of marginal tail probabilities and allows dependence across the grid. `Row.experiment` constructs these objects below.

## Standalone results for B.8 and B.9

`AHT.Size.Reference` starts with any `RES.Scan` and derives the chi-square tail bounds. `chiQuantile a J` is the generalized inverse of the Gamma(J/2, rate = 1/2) CDF at 1−a. Using positivity of the density on the positive half-line, `chiQuantile_spec` identifies the CDF value there and relates the quantile to the standardized critical value.

* `Scan.bonferroni_chisquare_quantile_bound` bounds the maximum standardized quantile by 8√(log log n) on the full deterministic upper grid. One sample size threshold works for all p. The quantile uses denominator j⁺.
* `Scan.chiBand` sums the actual chi-square probabilities of j⁺+1 closed bands indexed from 0 to j⁺, with centers based on denominator j⁻. For any fixed buffer and eventually nonnegative ηₙ=o(1/√(log log n)), `Scan.augmented_bonferroni_shifted_max_anti` bounds this sum uniformly by 2 exp(20) α ((j⁺+1)/j⁻) ηₙ√(log log n). The suprema over p of both the sum and the bound tend to zero. RES proves that the endpoint ratio tends to one. For versions expressed as products tending to zero, see `shifted_max_bound`, `shifted_max_limit` and `shifted_max_bound_limit`.

## Lemma B.10

`Transfer.delete_diag_mean` proves the exact identity for removing the diagonal using continuous linear maps on a real inner product space. `Transfer.expected_energy` applies mathlib's `IndepFun.integral_bilin` to compute the second moment of the sample mean under pairwise independence and common first and second moments. `Transfer.majorized` gives pointwise control on the operator event and an unconditional expectation bound. Applying Markov's inequality to the sum over the grid, `Transfer.transfer_rate` obtains A / ((1−q) M) plus the failure probability of that event. The application uses r = log log n and q = 2^(−a/dₓ−1).

`Projected.from_isotropic` computes the trace from the second moments of a finite-dimensional whitened basis. Given AA′ = I, `Projected.opNorm_le` and `Projected.project` bound the projection norm and establish isotropy and the trace identity after projection. `Projected.gram_bound` bounds a Gram difference by the sum of the norms times the norm of the difference. For the extended i.i.d. sample, `difference` and `Projected.majorized` compute the feasible minus oracle statistic and give its unconditional bound using the basis moments, envelope and population coefficient bound for the comparator. `NullData.array` supplies the endpoints in B.1 and matrix events in B.4.

## Lemma B.11

`Coupling.kernel` computes the probability of an auxiliary one given success or failure for the comparator, including p = 0 and p = 1. `Coupling.marginal` and `Coupling.mismatch` give marginal probability τ and mismatch probability |p−τ|. `Coupling.mismatch_integral` integrates the squared difference of two threshold indicators on a common uniform variable. `Coupling.residual_product` bounds the difference of two products. `Coupling.transport` obtains `Experiment.coupled` for any common measurable statistic from equality of the one-observation laws and independence within each sample.

`Coupling.extension` constructs a product measure for the original observations and independent auxiliary uniforms. `Coupling.Conditional` specifies the conditional Bernoulli law given W through bounded measurable test functions. Set U∗ = pV for a one and U∗ = p+(1−p)V for a zero. The two affine branches give a conditional uniform CDF at every threshold. A separate proof recovers the original indicator at p almost surely. `Coupling.Conditional.expected_mismatch`, `Coupling.Conditional.law` and `Coupling.Conditional.sample_law` establish the expected mismatch on the extension, equality in law jointly with W and equality of the full sample laws.

`Coupling.extend_design` applies the extension to `AHT.Design`. The zero population moment gives the null conditional Bernoulli law. For each deterministic comparator, the proof constructs a measurable success probability given W, identifies the joint sample law and bounds the mismatch probability by the L² norm of the comparator's population moment.

`Restricted.compare` compares the restricted fit pointwise with the comparator by minimizing the restricted criterion and using the diagonal identity. `Restricted.centering`, `Restricted.median` and `Restricted.split_diagonal` handle squared residuals, the median and the weight replacement error. In a real inner product space, `Restricted.restricted_moment` and `Restricted.absorb_bridge` control the population moment of the fit by two empirical errors and absorb the projection error when d ≤ c/2.

`Projected.bessel` bounds the norm of the comparator's population moment coefficients in L². `Projected.model` and `Projected.coupled_models` use conditional sampling, the null moment and isotropy of the projected instruments to construct `PairKernel.Model`.

`PairKernel.Model.cond_K` derives the conditional mean in B.11 from single-observation moments. `PairKernel.Model.mean_pair` computes the mean for one edge. `PairKernel.Model.disjoint`, `PairKernel.Model.shared` and `PairKernel.Model.equal_pair` compute product moments for disjoint edges, edges sharing one vertex and repeated edges. Counting ordered pairs, `PairKernel.Model.second_moment` obtains the second moment bound (C / w²)(5/J + 2/√n), where w = τ(1−τ). `PairKernel.Model.shared_covariance` subtracts the means and identifies the covariance for two edges sharing a row with the variance of the first projection.

`statistic_eq`, `oracle_eq_stat` and `coupling_eq` identify the original indicator formula, the sum of inner products of standardized vectors in B.12 and the kernel expansion of the coupling difference in B.11.

`Row.Valid.leverage_fourth` multiplies the maximum squared norm by the trace. Cauchy–Schwarz then bounds the population diagonal. `Row.Valid.fitted_projection` retains the empirical rate n^(−3/7)+√(J/n) before the sieve approximation term enters. This comparison also covers the C/n optimization tolerance in C.1.

## Lemma B.12

`Graph.group_by_support` groups four edges by vertex set for any sample size. A vertex appearing once gives expectation zero, so only sets of 2, 3 or 4 vertices remain. `Graph.survive_map` transfers counts checked by the Lean kernel to arbitrary vertex sets. `Graph.ordered_pairs` shows that twice the undirected sum equals the directed off-diagonal sum. `Graph.integral_fourth` expands the integral of the fourth power. `Graph.from_products` deduces `Moments.Expansion` from the product expectations in `Graph.Patterns`.

`Graph.Sample.edge_third` applies Cauchy–Schwarz to the second and fourth moments of a single edge. `Graph.Sample.oracle_expansion` derives the fourth moment expansion for the off-diagonal oracle statistic from independent, centered, isotropic vectors in a real inner product space with expected squared norm J and squared norm at most C J. `Graph.resample` uses independence and Fubini's theorem to resample one coordinate. `Graph.Sample.leaf` proves that a single occurrence gives expectation zero. `Graph.shape_two`, `Graph.shape_three` and `Graph.shape_four` classify graphs by finite enumeration, order-preserving relabeling and edge permutations. `Graph.Sample.contract` eliminates vertices of degree two to evaluate or bound the moments for two disjoint double edges, a four-cycle, two double edges sharing a vertex, a triangle with one doubled edge and a quadruple edge.

`Graph.Sample.centered_oracle` and `Graph.Sample.second_oracle` compute the exact mean and variance under independence. `Graph.Sample.degenerate` gives conditional mean zero for the inner product kernel given either vector. `Graph.Sample.unit_second` and `Graph.Sample.integrable_fourth` establish the standardized second moment and fourth-power integrability. `Graph.Dobler` states the external theorem as an implication with explicit i.i.d., degeneracy, integrability, centering and unit variance conditions. `Graph.marginal_data` assembles `Marginal.Data` from `Graph.Source` at each grid point. The remaining inputs are vector moments for one observation, the oracle formula, Döbler's bound and a Berry–Esseen bound for chi-square variables.

`Moments.disjoint_count`, `Moments.cycle_count`, `Moments.three_count` and `Moments.two_count` enumerate undirected edges in four ordered positions and multiply by 16 orientations. For a fixed vertex set the counts are 288, 1152, 864 and 16. `Moments.fourth` uses `Moments.Expansion`, K ≤ C J and J ≤ n to bound the standardized fourth moment discrepancy by (96 + 880 B) / J. `Marginal.standardNormal` derives the normal CDF derivative from mathlib's standard Gaussian measure and the fundamental theorem of calculus. `Marginal.Normal.rescale` gives a uniform scaling error of 2/n. `Marginal.chi_normal` converts the Berry–Esseen bound for Gamma and Gaussian measures to the form used on the grid. `Marginal.distance` combines the three distances. `Marginal.approximation` sums a geometric series on the dyadic grid to obtain convergence of the marginal error sum in `Inputs.approximation`.

`Graph.Dobler` fixes the reference CDF to that of `gaussianReal 0 1`. `Marginal.Comparisons` states the order-two case of Döbler (2024), Corollary 2.2, and the classical Berry–Esseen bound for chi-square sums as inequalities for the marginal laws. `Projected.graph_sample` and `Projected.iid` construct `Graph.Sample` from the NPQIV design and an i.i.d. sample generated by a function with zero population moment. `null_weighted` and `null_square` pull measurable weights out of conditional expectations to compute the first two weighted residual moments.

## From finite-sample bounds to uniform size

`Overlap.expand` writes the second moment of the ordered edge sum as a fourfold sum. `Overlap.count` bounds the number of overlapping indices. `Overlap.second_bound` derives the B.11 second moment bound from the three overlap cases. In B.12 only identical and reversed pairs contribute, giving the exact second moment 2(n−1)/n in `Overlap.degenerate_second`.

`Comparison.expected_maximum` bounds the expected maximum coupling error using Cauchy–Schwarz and the sum of squares. Summing 1/J and 1/√n in `sum_moments` gives 10B/J₀ + 2B m/√n, where m is the number of grid points. `coupling_tail` applies Markov's inequality to the maximum, giving the square root of this bound divided by the threshold. `DiagonalRate.uniform` proves the uniform diagonal rates for n⁻³ᐟ⁷, √(J/n), J⁻ʷ and d when w > 1/2. For every δ > 0, `DiagonalRate.restricted_fit` shows that the probability of exceeding δ(log log n)⁻³ᐟ⁴ tends to zero.

In `size_from_finite_bounds`, `Conditions.toInputs` establishes the two probability limits in `Inputs` using `Comparison.Bounds`, `DiagonalRate.Bounds` and `Marginal.Data`. The statistical model below supplies these objects through `Scan.Array`.

## From RES to the observed sample

`Scan.grid` uses the deterministic crossing of `AHT.RES.Scan` and the Gamma law. `Scan.growth`, `Scan.buffer`, `Scan.dimensions` and `Scan.normal` supply the grid conditions and the chi-square comparison with a normal law. `GammaLaw.concentration` gives both Laurent–Massart bounds in `Tails`. The normal comparison follows from the i.i.d. Berry–Esseen inequality and the law of the chi-square sum. `Scan.cost_scale` obtains a geometric envelope with ratio 1/2 for all a ≥ 0.

`Row.experiment` and `Row.split` construct the statistics on one extended space from an NPQIV design, a null function, a deterministic comparator, a whitened basis and empirical operators. `Row.coupled` relates the null and auxiliary laws. `Row.Valid.whitened` and `Row.Valid.projected` establish isotropy and orthonormal rows in Euclidean coordinates. `Row.compare`, `Row.Valid.transfer`, `Row.Valid.moment` and `Row.Valid.source` apply the preceding results to the criterion, moments and projection at each dimension. `Scan.Array.localized`, `Scan.Array.operators` and `Scan.Array.endpoint` derive localization, operator bounds and cost bounds from perturbation events for singular values and aligned operators and from the deterministic crossing bounds.

`Scan.size` bounds the limsup of the supremum over null laws for the NPQIV rejection event on the extended sample under RES. Along with `Tails` and the normal comparison for second-order kernels, `Scan.Array` specifies null rows, whitened bases, projections, comparator rates, minimization, deviations of singular values and aligned operators, and failure probabilities. `Scan.Array.Diagonal` also requires a finite-sample diagonal error bound outside the exceptional event.

`Row.Valid.population` controls the population diagonal by pulling out measurable factors in conditional expectations and using L¹ ≤ L². `Row.Valid.leverage_error` derives the pointwise weight error on the Gram operator event. `weighted_center`, `Row.Valid.fitted` and `Row.Valid.full_diagonal` combine diagonal centering, the restricted projection inequality, Bessel's inequality, minimization and empirical errors on the same sample. `Scan.Array.from_empirical` verifies `Scan.Array.Diagonal`. For the median, `Scan.Array.from_median` proves that the diagonal term vanishes identically.

## Conditions for uniform size

`Scan.size_of_empirical` uses `Scan.Prepared` to prove uniform size on the extended sample. `preserve` shows that discarding the auxiliary uniforms recovers the original i.i.d. law. `Observable.rejection` identifies the rejection probabilities through pointwise equalities for selection, critical values and fitted statistics. `adaptive_size` then uses `AHT.Adaptive.size_reduction` to prove `limsup (fun n => M.size (A.test n)) atTop ≤ α` on the original sample.

* The two Laurent–Massart bounds in `Tails` follow from the chi-square moment generating function. The published inputs are the chi-square normal comparison and Döbler's bound for second-order kernels in `Scan.Array.Dobler`.
* `Scan.Array` requires the second moment identity and norm envelope for the whitened basis, AA′ = I for the projection, approximate minimization, a comparator moment bound and good events for singular values and aligned operators. One exceptional event of uniformly vanishing probability covers all failures. The proof below obtains these conditions from `RES.Family` and the restricted sieves.
* `Scan.Array.Empirical` requires empirical errors for the fit and comparator under two weights and a projection inequality. B.7 and B.5 supply them. The median case τ = 1/2 needs none of these conditions.
* `Observable` and `law` identify each row with the corresponding null law and observable test. The proof below uses the matrix formulas in `RES.Family` to bound rejection probabilities.

## Empirical process bounds in B.7

`Scan.adaptive_size` uses the following empirical process bounds. For q ≤ 4/3, `Threshold.budget` gives the uniform rate n⁻³ᐟ⁷ + √(J/n), including the logarithmic term at q = 1. `Row.Valid.scale_bounds` and `Row.Valid.normalized_iso` check B.7 for the normalized diagonal weights in one-dimensional Euclidean space. `Row.vector_identity` and `Row.Valid.scalar_identity` identify the two deviations in B.7. `Threshold.tail_both` gives a joint failure probability of at most 2 exp(−J) per dimension. `Scan.failures_small` sums the probabilities over the grid and proves convergence to zero. `Scan.enlarged` adds these events to the exceptional matrix event while preserving all operators and statistics. `Scan.thresholds` invokes `AHT.Empirical.weighted_threshold`. In `Scan.Model`, the deviations follow from entropy, the conditional density, pointwise measurability, sieve inclusion and the Bousquet, Han and van der Vaart–Wellner inequalities. The proof below checks the conditions using retained directions, matrix events and unrotated statistics.

## Projections and matrix events in B.3–B.5

`NullData.row` constructs a `Row` from `RES.Family` with selected indices `S.slots n (G.observed n p x)`. The operator is the transpose of `EmpiricalPair.Λ` multiplied by an orthogonal matrix for the analysis. `NullData.objective_eq` proves invariance of the restricted criterion under rotation. The exceptional event is the preimage of the complement of `G.MatrixEvent` on the extended space. `NullData.array` derives `Scan.Array`, including the operator and singular value events, from matrix Bernstein, the RES matrix family and `Approximation` for the comparator. `NullData.keeps` uses `Selected.exhaust` and `Augmented.retains` to prove inclusion of the retained directions. Using `Power.Dictionary`, `Power.coordinate_norm` and `Bridge.projection_mono` from B.5, `NullData.bridge` reduces the projection inequality to smooth moment approximation on the retained subspace in `NullData.Smooth`.

## Proposition C.1

For `U : AHT.Size.NullData D G`, the optional field `U.badFit : ∀ n, ι → Set (Fin n → Z)` defaults to the empty set. Supply the following arguments to `NullData.relaxed`.

```lean
{C L : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L)
(hb : ∀ᶠ n in atTop, ∀ p, ‖D.moment (μ p) (U.comparator n p)‖ ≤ C / √(n:ℝ))
(hbad : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real (U.badFit n p) ≤ ε)
(hmin : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x ∉ U.badFit n p,
  U.objective n p i x (U.fit n p i x) ≤ U.objective n p i x (U.comparator n p) + L / n)
```

The result `U.Approximation (max C (√L))` is an input to `U.size`. The unrotated criterion `U.objective` equals `‖(adjoint (G.sample n p i x).Λ) (Transfer.avg (fun k => obs D (U.z n p i) h (x k)))‖^2`, where `obs D z h x = D.score h x • z (D.w x)`.

`Scan.Array.slack` proves that the contribution C²/(w√J) from approximate minimization is o((log log n)⁻³ᐟ⁴) uniformly over the grid. `Restricted.restricted_slack` converts the criterion tolerance into a C/√n projection error, which `Row.Valid.fitted` absorbs. The criterion tolerance remains a separate term even for the median. The comparison need only hold on an event of high probability.

## Sieve approximation and the rejection event

`Comparator.dimension` uses J_R from the paper, with S.d = d_x, S.e = d_x,ex and endogenous dimension S.d − S.e. `Comparator.Sieves` specifies the infimum of the population moment norm at each dimension. Nonemptiness, nesting and the definition of the infimum let `Comparator.select`, `Comparator.member` and `Comparator.bound` construct one deterministic comparator for the grid and prove the n⁻¹ᐟ² rate. Attainment of the infimum is unnecessary.

The Bonferroni denominator in `NullData.rejection` is the cardinality of `S.slots` after filtering, even when there is no crossing or K is nonmonotone. On the event in B.4, `NullData.on_matrix_event` uses `Localized.grid` to connect rejection to `cutoffRejection`, whose denominator is the cutoff. `NullData.rejection_bound` bounds the probability on the original sample and retains the matrix failure probability explicitly.

Theorem 3.2 and Proposition C.1 use `NullData.size`. Theorem 3.2 reaches it through `Sieves.exact_size` and `NullData.size_of_sieves`. In addition to `RES.Family`, the design, a zero-moment witness, the whitened dictionary and the fit, the inputs are as follows.
* `Comparator.Sieves` gives deterministic nested restricted sieves and approximation of the infimum of the moment norm.
* For Theorem 3.2, `NullData.Minimization` requires sieve membership and comparison with every sieve element. `exact_selected_fit` extends the selected minimizers to the full grid. `Minimizer.null_fit` gives L = 0 on every sample for all sufficiently large n. For C.1, `NullData.relaxed` needs only the objective bound against hₙ up to L/n on a high-probability event.
* `NullData.SmoothClass` covers entropy, conditional densities, pointwise measurability, approximation on the retained subspace and the Bousquet, Han and van der Vaart–Wellner results for general quantiles. The median case uses τ = 1/2 directly.
* `TroppInput`, `Tails` and `NullData.ExternalDobler` supply probability bounds. The original rejection event must be measurable.

The conclusion bounds the supremum over null laws of the original sample rejection probability asymptotically for the given matrix family. The main theorem uses `Coordinates.scores_eq` and `Coordinates.statistic_eq` to identify sample formulas across population coordinates and applies the size bound to a single observable test. In C.1, `SelectedApproximate.comparator_size` assigns the deterministic hₙ to omitted dimensions for the size proof alone. On selected dimensions the approximate minimizer satisfies the criterion inequality against hₙ. On omitted dimensions the two objectives agree. The common bound follows from `SelectedApproximate.comparator_bound`. When λ_n ≤ A/n, the penalty is at most M and the optimization tolerance is C/n, take L = AM+C. For the original dictionary, `AHT.Raw.mixed_volume_selected` handles approximate minimization and `AHT.Raw.regularized_selected_fit` handles exact minimization.

## Standalone results for B.10–B.12

All three results in `AHT.Size.NullData` use a design, null laws indexed by p, `RES.Family`, a whitened dictionary and a zero-moment witness. `Empirical.iid` denotes the original i.i.d. sample law. The proofs compare outer probabilities for arbitrary events.

* In B.10, `feasible_augmented_null_transfer` gives, for each real C and ε > 0, an M > 0 such that for all sufficiently large n, all p and every deterministic h satisfying `Small C n p h`, the probability that any absolute difference exceeds M/log log n is at most ε on the original sample. `Small` bounds only the population coefficients of the full whitened instrument vector at each slot. `Projected.majorized` uses this bound directly. To apply the matrix estimates, `baseline` places the zero-moment witness in the internal fit and comparator fields that do not involve h. No bound on the conditional moment norm, restricted sieve membership or minimization is required of h.
* In B.11, `restricted_estimator_augmented_comparison` uses `Comparator.Sieves`, `Minimization`, `SmoothClass` and `TroppInput` to construct one auxiliary array on the product extension. At every dimension and for every zero-moment h, `star_law` identifies its law with that of `oracleStat` on the original sample. The array and comparison event are common to all h. For each δ > 0, `comparisonProbability` takes the supremum over p of the probability that the maximum positive part exceeds δ(log log n)⁻³ᐟ⁴. This supremum tends to zero independently of B.12.
* In B.12, `augmented_marginal_dejong` allows any restricted class T₀. At each slot, `totalDistance` takes the supremum over real t of the absolute CDF difference. It then sums over slots and takes successive suprema over zero-moment functions in T₀ and over p. `marginal_bound` gives a bound of order 1/√J at each slot with a constant uniform over all zero-moment functions. The geometric sum tends to zero as the initial dimension diverges. The proof requires no restricted fit, matrix deviation bound or exceptional operator event.

`GammaLaw.tilt` compares two Gamma densities with equal shape and different rates. `GammaLaw.concentration` proves both inequalities in `AHT.External.LaurentMassart`. This lets `Scan.reference_growth` establish the grid growth condition for B.11 without an additional tail assumption.
