# Appendix A

The table gives the basic lower bounds and their prior constructions. The [result index](Results.md#appendix-a) also covers the versions with restrictions on the marginals.

| Result | Lean declaration under `AHT.LowerBound` | Scope |
| --- | --- | --- |
| Lemma A.1 | `priors` in `Priors`, using `Interpolation` | No external theorem parameters. |
| Lemma A.2 | `symmetric_priors` in `SymmetricPriors` | Assumes `CaiLow` as defined below. |
| Lemma A.3 | `FourierSpace.general_boundary` in `Three` | Finite local order. The boundary branch requires no Cai–Low input. The infimum of randomized risk tends to one for a fixed positive multiple of the composite rate. |
| Lemma A.4 | `FourierSpace.general_dense` in `FourierMinimax` | No local extension needed. For every γ < 1 some fixed positive multiple of the dense rate gives a limit inferior strictly above γ. |
| Lemma A.5 | `FourierSpace.threshold_lower` in `Three` | Finite local order and `CaiLow`. The infimum of randomized risk tends to one for a fixed positive multiple of the threshold rate. |
| Theorem 3.1 | `FourierSpace.minimax_finite` and `FourierSpace.minimax_infinite` in `FourierMinimax` | Binary tests, strict limit inferior for every α < 1. The finite case uses `CaiLow`. |

## Quantifiers and model

Use m = d_R, n = d_x − m for the coordinate dimensions, d = d_w, s = p_R/m, u = p_x/(m+n), and w = p_w/d. The natural number n in the rate definitions denotes sample size. `AHT.Main.Lower` defines all three rates, with the factor (log n)⁻² on the boundary term and (log n)⁻¹ on the threshold term. `lowerRate` takes the maximum pointwise. For infinite local order the dense rate suffices.

Assumptions 3.1 and 3.2 specify the conditional density, structural class and local perturbations.

* `Ball` and `Primitives` give the whole structural Sobolev ball, its null subset, one interior baseline in that subset, a smooth displacement compactly supported in the geometric region with absolute mass one, and the integral inequality for **every** null function and 0 < δ ≤ δ₀. This last form is equivalent to the infimum bound. The displacement is represented by its smooth zero extension.
* `StructuralDomain` allows nonempty open blocks of the stipulated positive finite volume, including the zero-dimensional second block. `Instruments` uses a bounded measurable support with nonempty interior. The hypotheses 1/2 < u ≤ w are explicit. For the local experiments `Local` quantifies over every smooth nonnegative compact perturbation of sufficiently small combined norm, with r ≤ m s. These proofs work even without invoking the paper’s additional inequality p_R ≥ p_x. The dense argument works whether a local extension exists or not.
* `canonicalProblem` imposes the conditional density and Sobolev moment bounds at arbitrary positive constants fixed before the limit, plus marginal absolute continuity on the two prescribed sets. The conditional moment uses the indicator score under the observation law. `Design.admissible` requires a nonempty identified set. Null membership is existence of a restricted solution. Alternative membership uses distance **at least** the stipulated value.
* `Problem.randomized` takes the infimum over all measurable [0,1]-valued tests of an iid sample. The two suprema in `Problem.risk` are separate. `Problem.minimax` restricts to binary tests, and `Test.mean_binary` and `Test.accept_binary` identify the error probabilities. The constants in `riskToOne`, `randomBound` and `lowerBound` are chosen outside the limit. `FourierSpace.individual_bounds` proves the three conclusions on the same problem. Its `Individual.threshold` field alone requires `CaiLow`.
* For the literal topological interpretation of “fixed supports”, `AHT.Common.Support.FixedMarginals` strengthens all three lemmas and the main theorem. `FourierSpace.marginal_individual`, `marginal_dense`, `marginal_minimax_finite` and `marginal_minimax_infinite` allow any additional predicate true of the two uniform marginals. This includes fixing both marginals to be uniform. `fixed_supports` proves exact topological support whenever the specified supports admit absolutely continuous marginal laws. This condition rules out adding isolated points that no such law can have in its support.
* The restriction norm uses almost-everywhere agreement on the support. In `AeRestriction`, `support_restrict` shows that an actual marginal support is also the support of its restricted volume. `FourierSpace.minimum_ae` proves the minimum extension result with almost-everywhere equality on such supports, or more generally on any subset of the support of its restricted volume. Continuity forces equality at every point of the set.

The external theorem `CaiLow` appears as a hypothesis in the finite-order bound. The lower bounds in this section are independent of the spline and extension inputs of Proposition A.1.

## Matching measures

`FiniteOn μ U` specifies an actual finite subset of U carrying the whole measure.
`MatchMoments` uses Bochner integrals for every natural order through L, including zero.
The one-sided result also gives equality of the integrals restricted to the closed unit interval centred at zero.
The proof uses Lagrange interpolation and Chebyshev identities in mathlib.
The positive and negative parts of the weights handle the two parities, with a zero contribution at unused nodes.
`atomic.atom_mass` computes the distinguished singleton's mass before applying the bound.

## External theorem

[Cai and Low (2011), Annals of Statistics 39, 1012–1041](Literature.md#t-tony-cai-and-mark-g-low-2011)
supply the two fields of the explicit proposition `CaiLow`.
Lemma 1 and §7 give symmetric measures supported on the finite alternation sets with difference of absolute moments equal to twice the uniform polynomial approximation error.
Section 3.1 gives a strictly positive Bernstein limit along even degrees.
`symmetric_priors` exchanges the indices to match the sign of the paper, adds the endpoint masses, and derives constants independent of L from the limit.

## Bumps

`Bumps` defines the common smooth profile and its odd companion.
`Bump.beta` factors the formula in the paper into a constant and mathlib's smooth zero extension `expNegInvGlue`.
`beta_inside` and `beta_outside` recover its two branches.
`profile_smooth`, `profile_compact`, `profile_center`, `profile_nonneg`, `profile_le_one` and `mass_pos` hold in every finite dimension.
The coordinate in `Bump.odd` is arbitrary.
`variance_pos`, `odd_mean`, `profile_odd_inner`, `odd_norm` and `abs_odd_bound` verify normalization, orthogonality and pointwise domination.
The integral argument reflects every coordinate at once, using symmetry in the remaining coordinates.

`Cells` and `Profiles` give the structural and instrument bump functions.
`dyadic_cells` gives the common count.
`local_support`, `localOdd_support`, `local_compact` and `localOdd_compact` prove compact support strictly inside an open cell.
`structural_normalized`, `auxiliary_normalized` and `structural_sq_rate` compute integrals over the cell times the unused rectangle.
`structural_maximum` gives exact height.
`localOdd_norm`, `localOdd_mean`, `local_inner`, `orthogonal_odd`, `orthogonal_cross`, `sum_profile_le_one`, `profile_l2_bound` and `localOdd_bound` prove the instrument identities and bounds using the given cell placement and side lengths.
The normalizing factor is written as the square root of the volume ratio.
`Tiling` and `Subcells` supply the containment, disjointness and side length relations for the complete grid.

## Design

`Design` defines the joint design on arbitrary reference probability spaces.
`p` uses the two structural subregions in each cell, the nonnegative instrument profiles and their normalized odd companions.
`p_inside`, `p_outside`, `perturbation_bound` and `p_lower` establish the stated lower bound of 7/8.
`integrate_X` and `integrate_W` prove the two marginal identities.
Both proofs require the measurable cells, their equal masses, and the equal profile means and zero odd means.
`Grid.law` gives the fixed instrument marginal. `Rectangle.balanced` supplies the structural conditions inside the given domain.

## Response

`Response` proves the pointwise bounds on the conditional response function.
`coeff_bound`, `cap_lip`, `excess_lip`, `perturbed_slopes` and `perturbed_size` handle the perturbed branch.
`clipped_slopes` and `clipped_derivative` give the interval [0,1] for the clipped response. The linear and zero branches have constant slopes.
`Regular.derivative`, `Regular.ac` and `Regular.integral` give derivative bounds and the fundamental theorem of calculus for every branch.

`Density` constructs the response density.
Given the regular branch H and the normalized design law conditional on w, `scale_pos`, `conditional_bound`, `cdf_bound`, `cdf_tail_bounds` and `cdf_mem` establish the constants and ranges used by the response density.
`density_integrable`, `density_integral`, `density_bounds` and `density_cdf` prove integrability, normalization, nonnegativity, the upper bound and recovery of the stipulated CDF on the central interval.
`conditional_moment` and `npqiv` integrate that probability against the law of X at fixed w and prove centering at the structural solution.
`Kernels` and `Identification` justify joint measurability and the conditional expectation interpretation.

## Separation

`Separation` proves separation from the whole null class in a real inner product space.
The function `expansion` implements the orthogonal expansion of the conditional moment.
`cap_add_rem_integral` transfers the geometric lower bound from the absolute deviation to the two integrated terms.
`projected`, `bessel`, `quarter_bound` and `split_bound` use mathlib's finite Bessel inequality and the count of vanishing coefficients.
`class_distance` proves the exact lower bound with the factor 1/√8 after rescaling and taking the infimum over a nonempty class.
It requires the orthogonality properties and the coefficient constraints, including the geometric assumption and the count of vanishing coefficients.
Expansion, Model and Distance connect the coefficient expression to the conditional moment.

## Uniform instrument law

`Instruments` connects the instrument profiles to `Design`, `Response` and `Separation`.
`Grid` records the domain and the chosen cube geometry.
`Grid.law` is normalized Lebesgue measure restricted to the domain. The probability instance and `Grid.average` justify the volume factor in the inner product.
`Grid.profiles` supplies the actual L² vectors and all orthogonality facts required in `Separation.Profiles`.
`Grid.design_pos`, `Grid.design_integral` and `Grid.response_coeff` specialize the earlier calculations using the computed integrals and the concrete bounds, including the coefficient 5/32.

## Coefficient expansion

`Expansion` proves the conditional moment coefficient formula for the constructed design.
`Grid.threshold` uses the offsets z = y − h★ and t = Δδv to express the four branches using indicator functions.
`weighted_threshold` multiplies by the concrete design, and `evaluate_eq` rearranges both finite sums.
`integrableCoeff_of_measurable` and `average_threshold` justify integration on the structural domain.
`expansion_rep` proves that the resulting pointwise expansion represents the vector `Separation.expansion` almost everywhere under the uniform law.

`ConditionalDesign` builds the normalized law of X conditional on w using `Measure.withDensity`.
`xLaw_prob` proves normalization from the balance and measurability conditions on structural cells.
`xLaw_threshold` identifies its threshold average with the integrated coefficient formula.
`branch_geo`, `branch_first`, `branch_aux`, and `branch_else` recover the four cases of the original threshold.
`branch_regular` and `branch_size` prove the regularity and uniform bound for that threshold using the actual instrument grid.

## Conditional model

`Model` instantiates the density at each (x,w) for the balanced design, with a normalized structural reference probability μ.
`response_probability` and `response_bounds` establish the required normalization and range.
`moment` is the iterated integral of the conditional density over the event that y lies below the candidate function.
`npqiv` proves that this integral is centered at the designated solution.
`avgVector_rep` and `momentVector_rep` identify the actual L² vectors of the two conditional averages and their scaled difference.

## Concrete distance bound

`Model.distance` in `Distance` proves the separation inequality for the actual iterated conditional moment and its L² norm.
The restricted candidates satisfy the geometric assumption in the reference measure scaled by V.
For the structural solution the hypotheses are equality with the displaced baseline on the geometric region and being below or equal to the baseline on at least J/4 first subregions.
The vanishing coefficients, positivity and transfer of the geometric bound are derived in the proof.
This closes the link from the concrete coefficient expansion to the separation inequality for a balanced geometry.
`BoundaryChoices` and `DenseChoices` construct the alternative families and verify these hypotheses.

## Joint observation law

`Kernels` realizes these formulas as a joint probability measure in the coordinate order W, X, Y.
`derivative_measurable` factors the piecewise response through a continuous family of functions of seven measurable real parameters.
`f_measurable`, `xKernel`, `yKernel_markov` and `conditional_markov` justify both Markov kernels.
`joint_probability`, `joint_W`, `conditional_X` and `joint_X` verify normalization and the specified marginals.
`score_mean` and `npqiv_conditional` derive the indicator expectation under the conditional joint law.

## Link to Section 2 and the core model

`Identification` defines `Model.core` as a common `AHT.Design`, with candidate functions bounded by B, and `obsLaw` as the joint law described above.
`conditional_expectation` proves the almost everywhere equality between the conditional expectation under this observation law and the earlier computed function of W.
`core_norm` uses the measure-preserving projection onto W to identify its norm with the L² norm used in the proof of separation.
`structural`, `null`, and `alternative` derive the solution property, the null implication for restricted solutions and the separation lower bound for `Classes.separation`.
The three choice constructions prove class membership and geometry. The likelihood comparisons are given below for each family.

## Boundary family

`BoundaryFamily` treats the observation laws for Lemma A.3.
The geometric inputs specify the structural bumps' height and masses and the direction's bound and L¹ normalization.
`Trace` records the pointwise form of a candidate on the relevant regions, with shift s between zero and one, including the two endpoint constructions.
`local_coeff`, `offset_coeff`, `cap_coeff`, `rem_coeff`, `centered_coeff`, `signed_coeff` and `affine` prove the common affine law formula in the normalized measure.
`same_law` and `same_product` prove equality of the probability measures for matching vectors with different shifts.
`separated` gives the core distance bound when at least a quarter of the coordinates equal −Δ.
`LocalBudget`, `Regional`, and `BoundaryChoices` verify the regional values and Sobolev membership under the primitives.

## Coordinate likelihood

`Likelihood` covers the affine change and the conditional contribution to the variance in the mixture comparison for Lemma A.3.
`affine_update` derives the exact coefficient of a single changed coordinate.
`Model.likelihood` proves the multiplicative identity for the conditional densities everywhere, including where both vanish.
`U_mean`, `U_sq` and `U_sq_bound` calculate conditional moments using the actual conditional probability kernel of Y.
The next two modules integrate the second moment over X and W.

`Slope` and `CoordinateMoment` integrate the [second moment of a single coordinate](../AHT/LowerBound/CoordinateMoment.lean#L156-L176) over the design distribution.
`Grid.centered_norm` computes the exact squared norm of a centered profile.
`slope_second` bounds the perturbation under the instrument law.
`BoundaryFamily.score_mem`, `score_mean` and `coordinate_second_moment` prove square integrability, mean zero and the bound ν²δ²/(32J) under the actual joint observation law.

`ProductLikelihood` proves the change of measure at the response, full observation and product levels.
`joint_shift` and `iid_shift` identify the probability laws by weighting the reference law with the nonnegative likelihood ratio.
`iid_rnDeriv` then gives the almost everywhere Radon–Nikodym derivative for any two traces differing in one coordinate.

## Matched mixture moments

`MixtureMoment` derives the signed likelihood mixture's exact second moment from the finite prior measures and the iid product formula of `Mixture`.
`Match.second_moment` gives the binomial identity for all sample sizes.
`Match.second_small` proves the bound 4/16^(L+1) whenever n times the score second moment is at most L/(16e) and the priors match through order L.
`Match.second_series` retains the series starting at L+1 as a function of the sample size and the score variance. Under the sample size restriction, `tail_bound` extracts (16e)^(−L−1) before summing to e^L.

`CoordinateTest` converts the matched second-moment bound to a comparison uniform over measurable randomized tests.
`Match.coordinate_test` centers a test at one half before integrating its change of measure.
`BoundaryFamily.one_coordinate` invokes the actual iid laws and obtains 1/4^(L+1) for a single replaced coordinate under the stipulated sample-size condition.

`ProductPrior` proves the telescoping comparison for any pair of discrete product priors.
`Prior.resample` interchanges a fresh draw and an existing coordinate by a weight-preserving involution.
`Prior.variation_bounds` takes a separate supremum over tests and the other coefficients for each coordinate. `Prior.telescope_box` sums these suprema before applying the uniform single-coordinate bound.

## Finite-sample risk

`AtomCount` and `BoundaryRisk` implement the prior comparison and the two testing errors in Lemma A.3.
`Prior.hoeffding` factors the exponential moment over the independent cells. `Prior.miss_bound` uses the one-sided bound with r = p★ − 1/4 ≥ 1/4 to charge at most exp(−J/8) for the exceptional set.
`BoundaryFamily.compare` applies the likelihood comparison to the family and both discrete priors, with a common finite support.
`null_power` and `alt_miss` use the actual sample measures in `Problem`.
`finite_risk` and `randomized_bound` give 1 − exp(−J/8) − J/4^(L+1) for the worst-case error sum and its infimum over randomized tests.
These theorems take `Choices` as input. Its fields specify the regional traces and class membership of the structural families, the regularity of the observation law, and the lower bound from the geometric assumption.

## Boundary rate

`Resolution` and `BoundaryResolution` implement the dyadic rounding and the scale comparison in Lemma A.3.
`cells_bounds`, `J_tendsto`, `J_le` and `total_tail` show the required growth and decay.
`amplitude_product`, `smooth_product`, `sample_size` and `distance_scale` establish both rpow identities, the condition for the one-coordinate bound, and a fixed positive constant for the boundary rate.

`BoundaryLimit.boundary_limit` (full declaration `AHT.LowerBound.boundary_limit`) proves `Problem.riskToOne (boundaryRate s w)` on a single NPQIV problem at fixed B, τ, classes and law predicate.
The objects quantified by `BoundaryAt` include an instrument grid, a balanced structural geometry, a model with the specified amplitude and attenuation, and choices of the structural functions.
`LocalAttain` constructs these objects at all sufficiently large levels, giving Lemma A.3 after the common replacement.

## Dense lower bound

`BoundaryFamily` allows a variable constant offset and 0 < Δ ≤ 1.
The boundary construction uses offset 3 and Δ = 1/(4L²). The dense construction uses offset 0 and Δ = 1.

`DenseSigns` treats the random signs in Lemma A.4.
The bijection between indices and K pairs allows any ordering.
`paired_zero` and `inactive` give the zero sum and K locations with negative sign.
`mgf` and `chi` derive the product of hyperbolic cosines and its exponential bound.

`DenseMoment` and `DenseTest` handle any mean-zero square-integrable scores with disjoint supports and nonnegative likelihood ratios.
`Experiment.cross_moment`, `mixture_integral`, `mixture_second` and `centered` integrate the single and product likelihood ratios and the centered mixture under the baseline.
`test_bound` derives the resulting bound on the difference of expected rejections.

`DensePair` and `DenseLaw` specialize this calculation to the paired signs under the joint NPQIV model.
`dense_affine` derives the change in the conditional mean and `pair_disjoint` uses disjoint instrument cells.
`dense_likelihood` and `dense_reweight` prove the likelihood identity and change of measure.
`pair_energy` evaluates the squared norm by orthogonality of the even and odd instrument profiles. `pair_second_tail` bounds the paired second moment using the tail constant.
`experiment_exponent_tail` retains its square in the exponent. `small_amplitude_tail` selects the amplitude before the sample size, using the bound exp(C_tail² η⁴/256).

`DenseRisk`, `DenseResolution` and `DenseLimit` combine these bounds to prove the dense rate.
`Dense.randomized_bound_tail` handles the finite sample. `pairable` shows that the chosen dyadic level admits a pairing. `dense_limit_tail` allows any common upper bound on the tail constants, and `tailConstant_le` supplies 1/32 for the full family.
`dense_limit` concludes `Problem.randomBound (denseRate w) γ` with a lower bound (3 + γ)/4 on the limit inferior.
`DenseAttain` supplies `DenseAt` with regular laws for all sufficiently small amplitudes.

## Threshold lower bound

`ThresholdCalibration` proves the bounds on the absolute moments, the two concentration events, the ratios and the cancellation used for the common offset. `Pair.separation` proves the factor 5/32 in the threshold separation argument given the geometric and local coefficient inequalities.

`PriorConcentration` and `ThresholdRisk` supply the finite product comparison for the threshold priors.
`Prior.average_bound` applies both signs of Hoeffding’s inequality to the empirical average of the absolute coordinates. Each prior contributes at most 2 exp(−2J(c_DΔ/32)²).
`Threshold.Experiment.compare` integrates over the full supports of both symmetric priors.
`finite_risk` and `randomized_bound` charge both exceptional sets.

`ThresholdResolution` and `ThresholdLimit` prove that the two exceptional probabilities and the prior comparison errors vanish, and derive the separation constant.
`Threshold.threshold_limit` gives `Problem.riskToOne (thresholdRate s)` from the external input `CaiLow` and a realization of `Threshold.Experiment`.
Fix Cη ≤ 1 and enlarge the grid by C₁ = 16^(1/(s+1)). Then Cnδ/J ≤ L/128 ≤ L/(16e). The product comparison costs at most n^(1−4log 16) for all sufficiently large n.
The realization requires the shifted one-observation law, its variance and the two good-event memberships in the problem. It does not require a testing error bound.

`ThresholdSlope` and `ThresholdDensity` use the half-open version of the derivative of the clipped term. This assigns explicit values at the two breakpoints.
`D_total`, `D_cdf`, `D_abs`, and `local_bounds` give its cancellation, integrated CDF, absolute integral and the nonnegativity of the perturbed density.
`ThresholdModel` assembles the response on all structural regions. `Setting.integral`, `cdf_eq` and `f_bounds` hold for the full parameter box.

`ThresholdLaw` constructs the joint measure with respect to the product of the instrument law, structural law, and Lebesgue measure on the response. The density is jointly measurable and normalized.
`ThresholdLikelihood` proves `Setting.shift`, `score_mem`, `score_mean` and `score_second` with upper bound δ/J under the coordinate reference law.
`score_conditional` splits the response integral into the central strip and the tails. `score_second_split` integrates the separate terms over the design. The strip contributes order δ/J and the tails contribute order δ²/J.

`ThresholdMoment` and `ThresholdIdentification` prove the conditional score representation, its two coefficients, the independence and prescribed marginal laws of W and X, and the lower bound by projection onto the odd instrument profile.
`ThresholdTrace` verifies the pointwise clipping, coefficient ranges, adjustment, common offset, and conditional moment zero for the stated regional form of the structural functions.
`ThresholdProblem` proves the 5/32 lower bound on the actual L² norm and membership implications.
`Threshold.realize` supplies all one-observation and testing-problem inputs of `Threshold.Experiment`.
`LocalScale` and `LocalAttain` supply the amplitudes and `ThresholdAt` families used by `AHT.LowerBound.threshold_limit`. The symmetric priors are obtained from `CaiLow`.

## Common outcome replacement and combined lower bounds

`Randomization`, `Replacement` and `ReplacementMoment` implement the parameter-independent replacement of the response.
`Replacement.draw` has an explicit density bounded by r and a CDF equal to τ over [−B,B].
`noise` implements independent replacement with probability 1−r.
`conditional`, `norm`, `identified` and `separation` relate conditional expectations and L² distances under the different measures.
`Channel.sample_law` and `Channel.pull_mean` establish the full product-law and randomized-test identities.
`Transfer.risk` and `Transfer.randomBound` prove that a common randomization preserves lower bounds when the target problem admits all transformed laws and their rescaled separation.

`Combined` covers the testing reduction in Theorem 3.1.
`FiniteLevels.original` obtains the randomized lower bound directly from the three dyadic families, with no input on risk or total variation.
`dense_lower` and `finite_lower` include the independent replacement step and conclude the lower bounds on binary tests for the dense-only and three-term cases.
They require the appropriate dyadic realizations, the closure of the stated law predicate under replacement into the target bound, and, for the finite case, the explicit Cai–Low input.
The realization uses the geometric and Sobolev constructions below.

`ObservationDensity`, `OriginalDensity` and `ReplacementDensity` complete the conditional density verification under response replacement and the construction of the observation laws.
`ObservationDensity.coreDensity` proves the conditional expectation identity for every measurable joint event.
Both original laws have bound max(1,3c/2).
`Replacement.density` proves the disintegration formula for the retained and fresh mixture under the new law and its density bound r(C+1).

`PrescribedBounds` removes the law-closure premise from the combined lower bounds.
`prescribed_finite` and `prescribed_dense` allow arbitrary positive density and moment-radius bounds and any fixed linear realization of a normed function space.
`Replacement.ball` transports the original moment versions across the two laws, which have the same instrument marginal.
`Replacement.close` proves both marginal absolute continuity requirements, the conditional density bound in the core design, and the moment bound simultaneously.
The reference measures for the marginals can be Lebesgue measure restricted to the prescribed supports.
`Individual` applies the replacement to the three randomized conclusions separately. `SobolevMinimax` and `FourierMinimax` specialize them to the Sobolev bounds.

`OriginalRegular` proves that both observations satisfy `originalRegular` once their explicit deterministic moment functions admit representations of bounded norm in the chosen function space.
The X reference measure must dominate the fixed structural law and the W reference measure must dominate Lebesgue measure on the instrument domain.

`CoefficientBounds`, `Realization` and `MomentRegular` cover the passage from the two instrument-profile inequalities to the common moment bound.
Equal masses and disjointness imply J times the mass of a first cell is at most one. This gives bounds on the four coefficients for all candidates.
`Model.regular_law` supplies the law predicate for both dense and boundary laws from the fixed and local profile inequalities, K + M ≤ kδ and νδJ^w ≤ 1.
The explicit uniform radius uses only k, the profile bound, and the fixed envelope parameters.
`ThresholdRegular` proves `Threshold.Setting.regular_law` using only the two fixed profiles. Its intercept and slope have absolute value at most one by the score bound and orthogonality.
`Restriction`, `InstrumentSobolev` and `Sobolev` derive the two profile inequalities for the chosen realization.

## Geometry

`Tiling` proves that any set with nonempty interior in a positive dimension contains two disjoint cubes. It constructs the finite coordinate enumeration, the local cubes and their common side length, and `Tiling.grid` for the instrument profiles. For the common dimensional product D, `Window.dyadic` supplies both the structural and instrument tilings with exactly the same number of cells.
`Subcells` constructs the two displaced subcells of side length one eighth and the placement in X, including `Rectangle.balanced`. `Uniform` proves the rectangle projection formula for normalized Lebesgue measure in both the full-dimensional case and the coordinate product case. These modules implement the geometry of the construction region.

`Structural` proves the exact local and auxiliary masses under the normalized law. The structural linear combination is smooth, compactly supported in the coordinate rectangle, and nonnegative for nonnegative coefficients. The regional identities `combination_first` and `combination_aux` give the two traces needed by the structural functions, independently of the values elsewhere.

`Construction` takes a measurable bounded baseline and displacement with the prescribed support and absolute integral. At each resolution `Baseline.model`, `family`, `auxiliary`, and `setting` construct the response models and the structural profiles for all three lower bounds from the two tilings.
`StructuralClass` separates the normed realization of the maintained ball and the local extension assumption from their consequences. `Interior.perturb` and `Interior.direct` prove ball membership after the geometric displacement. `LocalExtension.null` and `alternative` derive the two regional traces under the quantitative size requirements.

`LocalBudget` proves a common upper bound 7Cη for the two structural perturbations from the local profile scaling and the auxiliary norm bound. The coefficient ranges [0,2δ] and [0,5δ] include both the boundary and threshold constructions.
`Regional` normalizes the geometric assumption, derives the bounds on the signed integral correction, and connects the structural functions supplied by the local extension to `BoundaryFamily.Trace`.

`BoundaryChoices` and `ThresholdChoices` construct all required null and alternative structural functions for the two local experiments using `LocalBudget`. Only the extension, size, geometric and law conditions are used. No pointwise structural traces are required as separate inputs.

`DenseChoices` uses the baseline itself as the structural null function. The alternative combines full-dimensional bumps and the fixed displacement. `Dense.choices` derives the two membership and trace conditions for every paired sign vector. The required functional inputs are the maintained ball, the direct restriction and norm bound for smooth functions, and the same profile scaling as in the boundary calculation.

`Domains` and `UniformRegular` combine the two aligned grids, the amplitude and the attenuation. They give a single explicit envelope for both kinds of observation laws, independent of the sample size and the parameter vector. `Smoothness` isolates the remaining fixed-space profile estimates.

`DenseAttain` constructs `DenseLevels` for a fixed normed-space realization, given `Smoothness`, `DirectLift`, the interior and geometric assumptions, and the marginal and scalar bounds. The dyadic family, its laws, traces and risk are all derived.
`LocalScale` chooses one amplitude which is simultaneously admissible for both local experiments, including the response CDF and threshold margin requirements.

## Intermediate normed-space endpoints

`LocalAttain` constructs both local parts of `FiniteLevels` and takes a single common radius from the two profiles. `minimax_dense` and `minimax_finite` (namespace `AHT.LowerBound`, module `Minimax`) combine all constructions with the prescribed density and moment bounds. The returned lower bounds apply to the same fixed problem as n varies.
The proof constructs the testing experiments and dyadic families and establishes law regularity and the structural traces.

This intermediate statement uses `Smoothness` for each of the two domains. It requires the scaling inequalities for the structural and instrument profiles in the intended normed function spaces. `Interior` and `DirectLift` require the bounded representatives of the structural ball and the restriction map for smooth functions. `LocalExtension` and `Geometry` encode the two local assumptions. The finite case uses `CaiLow`. The generic endpoints are checked under these hypotheses. The next modules prove the profile estimates in the Fourier norm.

## Derivative estimates

`DerivativeScaling` and `Blocks` prove the subcell dilation formula for the norm of every Fréchet derivative and the integral of its square. The identity `Block.series_energy` accounts for the factor 1/J and the sum of the squared coefficients. `Block.series_bound` gives the pointwise derivative bound with the maximum coefficient. Both use the disjoint supports of the derivatives.

`FourierDerivative` and `FrequencyBound` use mathlib's Schwartz-space Plancherel theorem and the exact Fourier multiplier of each directional derivative. The coordinate conversion to Euclidean space preserves volume. `fourier_interpolate` interpolates the energy estimates at ⌊p⌋ and ⌊p⌋+1 and includes the integer case. The Fourier weight is (1 + ‖ξ‖²)^p.

`SobolevScaling` gives `Block.scaling` for the exact Fourier H^p norm and `Block.scaling_max` for coefficients controlled in maximum norm. The rate uses the full real order p. `Restriction` formulates the elementary comparison with any smooth compact extension, and constructs a compact cutoff identically one on the bounded instrument domain.

`InstrumentSobolev` proves `Tiling.localProfiles` from this restriction property. The normalization for the signed bumps cancels the 1/J in the squared coefficient average. The remaining constants depend only on the two fixed cubes, the dimension, and the instrument order.

`SobolevSum`, `DerivativeSup` and `StructuralSobolev` prove the uniform structural bound in the sum of the Fourier H^p norm and the maximum of the derivative operator norms up to order r. This controls every coordinate partial through order r.
`sobolev_controls` in module `Sobolev` supplies the entire `Smoothness` input from the bounded domain, the nonempty open construction regions, and `Restriction` for the instrument space. No scaling inequality for the profiles is required as a premise at this point.

`SobolevMinimax` concludes `sobolev_dense` and `sobolev_finite` with all Sobolev scaling proved. It uses the restriction property for the chosen instrument space, the baseline and direct lift for the structural space, the geometric conditions and, in the finite case, local extension and the Cai–Low input. Below, the rectangular support specialization handles matching the partial and full coordinate constructions.

## Common structural support and the minimax theorem

`Coordinates` and `StructuralDomain` combine the partial and full coordinate constructions on the same X with normalized Lebesgue measure. The coordinates are reordered as a product of blocks of dimensions m and n. The second block may have dimension zero. The measurable equivalence joining the blocks is open and preserves Lebesgue measure. Both constructions use the same baseline and geometric displacement.

`CoordinateNorm` uses actual coordinate partial derivatives through order r for Assumption 3.2(i). It bounds their supremum by the operator norm estimate proved above. `LocalNull` states this assumption in the given coordinates. `StructuralData` includes the baseline, containment of the maintained ball, the displacement v as a bounded element of the structural space, its absolute mass, and the integral separation in (ii).

`Canonical` covers Theorem 3.1 using the three lower bounds in Appendix A.
`canonical_dense` handles the case with no finite local smoothness, and `canonical_finite` returns `Individual` with the explicit `CaiLow` argument confined to its third field.
The notation is s = p_R/m, u = p_x/(m+n), and w = p_w/d. The density bound and moment radius can be any positive constants. The limit inferior concerns all measurable binary tests on the constructed problem.
The fixed structural and instrument spaces in these two declarations use linear evaluations. Both require the elementary restriction property on smooth compact extensions. The structural representatives must be measurable and bounded by B, with some uniform slack at the baseline for the finite case. The geometric displacement must already be represented in the structural space.

## The concrete Sobolev spaces

The main endpoints are `AHT.LowerBound.FourierSpace.minimax_infinite` and `AHT.LowerBound.FourierSpace.minimax_finite` in `FourierMinimax`. They specialize the lower bound to the real inhomogeneous H^p restriction norm on each support, with p_x/(m+n) > 1/2 and p_w/d ≥ p_x/(m+n). The finite case uses only `CaiLow` in addition to the model parameters and structural assumptions. The infinite case needs no external input.

`FourierSpace` represents a whole-space function by the real part of the inverse Fourier transform of (1 + ‖ξ‖²)^(−p/2) F(ξ) for a complex L² coefficient F. Integrability of (1 + ‖ξ‖²)^(−p) and Hölder's inequality give the uniform pointwise bound on structural functions. `FourierSmooth` proves exact pointwise inversion and the norm formula for the weighted Fourier transform of every compactly supported smooth function.

`FourierRestriction` uses the orthogonal complement of the kernel of restriction to give one representative per function. `minimum` proves attainment of the minimum extension norm. `smooth` gives the restriction inequality. This works in full coordinates and after reordering the structural coordinates. `FourierBall` constructs the maintained class from the whole closed ball and the null class from any nonempty subset, using a common envelope with a margin of one.

`FourierPrimitives` assumes precisely the local extension and integral separation on these functions. The displacement is a smooth function compactly supported inside the geometric region after joining the two coordinate blocks. Its membership, boundedness and measurability follow from the construction. `FourierMinimax` also proves the instrument restriction property and uses it to instantiate the existing bounds. The support sets are measurable, the instrument set is bounded with nonempty interior, and the structural region and second block have positive finite volume. The density and moment radius may be prescribed independently. The laws in `canonicalProblem` have marginals absolutely continuous with respect to Lebesgue measure restricted to the given sets.
