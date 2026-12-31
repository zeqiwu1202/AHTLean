# Engel curve restrictions and p-value bounds

The results in `AHT.Applications.Engel` use the given sample and selected dimensions. The bounds are conditional on the annual data, feasibility of the numerical trial and coverage by the stated coefficient regions.

## Restrictions

* `Adding` adds a constant column to seven contrasts. Equality of left and right matrix inverses shows that eight shares in a linear space summing to one admit a representation by seven functions in that space. The constant is 1/8. Horizontal shifts are common across goods and vertical shifts sum to zero.
* `Quantity` differentiates quantities at positive prices and expenditure and characterizes monotonicity on a nondegenerate closed interval using one-sided endpoint derivatives. For two goods, `two_good_monotone` applies the derivative criterion to the food share and its complement, giving $0 \le h+h' \le 1$. `Quadratic` characterizes nonnegativity of a quadratic on a closed interval, including concave, linear and constant functions and coincident endpoints.
* `Revealed` defines GARP through the reflexive transitive closure of weak budget comparisons. At each point let k count the unreachable points. It increases strictly along a strictly cheaper comparison. Choose D bounding both absolute cost differences and reciprocals of positive differences. Utilities −(1+D²)^k and multipliers D(1+D²)^k solve the Afriat inequalities. The converse propagates utility inequalities along paths. `Utility` takes the lower envelope of finitely many affine functions to construct a locally nonsatiated utility and uses local nonsatiation for the converse.
* `Afriat` substitutes demand bundles from shares and prices into every comparison and verifies adding up and cost difference scaling. Translate and positively rescale utilities. Multiply each multiplier by its budget and apply the same rescaling. The first utility becomes zero and the multipliers sum to the number of budgets. Inverting the transformation proves equivalence. There are 408 × 100 × 99 comparisons.
* In `Shape`, `shape_mem` places the shape-invariant system in the relaxed linear space using the quadratic reference function, vertical shift columns, first derivative times a shift column and quadratic coefficient times two shift columns. The argument assumes the selected reference columns are quadratic in expenditure. Checking the empirical columns for interior knots is outside the proof.

## Restricted fits

[Selection](../AHT/Applications/Engel/Selection.lean) uses the cost $F=Q_J$ for mean curves and $F=Q_J+P$ for regularized quantile curves. The upper bound $U$ is the cost of a feasible trial. For a nonempty sieve $S$, a cost bounded below and fixed $\varepsilon>0$, `attainable` proves that one can choose an exact minimizer whenever one exists and otherwise choose a feasible fit with $F(\widehat h)\le\min\{U,\inf_S F+\varepsilon\}$. Both cases give the same cap $U$.

`box_cover` bounds finitely many coordinates, positive multipliers and strict indicator gaps at one box size. `indicator_cell` verifies the prescribed indicators, including equality. On each compact box with rational endpoints, `Regular` requires continuous dependence on the parameter vector and measurable dependence on the sample for the constraint violation and the local objective. Each fixed indicator vector may have a different continuous objective. The hypotheses of `measurable_choice` include a countable cover by these regions, agreement of the local objectives with $F$ there and measurability of $U$. These hypotheses describe the input to the selection argument.

`RationalBox.parameters` gives the bounds on ordinary coordinates and positive multipliers. `RationalBox.points` proves density by clipping rational vectors to the box. `measurable_nonempty` tests constraints at these rational points to arbitrary accuracy. `minimum` adds a cost threshold to the constraints. `compact_choice` fixes successive coordinate minima in the given order. Finally, `measurable_choice` selects the first eligible region in the supplied enumeration, giving priority to a global minimum. No continuity across indicator vectors is required.

## Mean Engel curves

* `Normal` and `MeanP` transform each year and good by the square root of the weight and project orthogonally onto the finite-dimensional range to solve the normal equations. Expanding squares bounds the diagonal simultaneously for all candidates. Zero weights and rank-deficient designs are allowed.
* `Annual` and `Trace` expand each annual Kronecker product entry. Each annual block is a nonnegative multiple of a Gram matrix. Its eigenvalues are nonnegative, sum to the trace and have squared sum equal to the squared Frobenius norm. Cauchy–Schwarz over all 160J entries gives D ≤ √(160J) V, and nonnegativity gives V ≤ D. Here D is the weighted sum of squared residuals. `Ratio` treats the two signs of the numerator separately. `Mean.capped_pvalue_lower` applies to every feasible fit with cost at most the trial value. `Mean.pvalue_lower` applies this result to the selected fit, uses 20 years, eight goods and 140J degrees of freedom and requires a positive lower bound on the diagonal.

## Quantile Engel curves

Appendix H uses eight years and one quantile at a time. Both $Q_J$ and $D_J$ use the indicator $1\{Y\le h(X)\}$. The statistic uses their difference at the fit, divided by $\tau(1-\tau)\sqrt{8J}$.

### Annual penalty

With one regressor, multiplying the annual objective by $n_t$ gives the squared moment sum divided by $n_t$ and the penalty $9P_{n_t}$. The [scaling and indicator identities](../AHT/Applications/Engel/AnnualPenalty.lean) connect these terms to Appendix C. The [best affine approximation](../AHT/Applications/Engel/AffineResidual.lean) is an orthogonal projection in the reference space. The squared residual norm and the sample variance give a [positive quadratic form](../AHT/Applications/Engel/SplinePenalty.lean). For splines bounded on a bounded support of finite positive volume, an orthonormal basis gives nonnegative weights, including the zero-variance case.

### Bounds with regularization

1. On the compact observed range, linear independence of the spline basis and the bound on shares give a finite box for all coefficients. [Coefficient intervals](../AHT/Applications/Engel/Region.lean) bound each fitted share. Splitting preserves coverage. An indicator is one at equality. Dropping the cross-year Afriat constraints permits separate lower bounds for each year.
2. For [NPQIV](../AHT/Applications/Engel/Enumeration.lean), enumerate all joint indicator patterns when at most six indicators remain free. With more than six, use intervals for each component of the moment sum and a separate bound for the diagonal. In both cases add the sum of the minima of the weighted squares.
3. For [QR](../AHT/Applications/Engel/Tangent.lean), tangent planes bound the squared moment and the penalty. The penalty plane is minimized at interval endpoints, and a negative lower bound is replaced by zero. Each household uses one indicator for both the moment plane and the diagonal. A linear adjustment uses the restriction on the fitted share implied by each indicator value. Taking the larger of the adjusted and unadjusted bounds preserves validity.
4. Take the minimum over regions for each year and sum the eight bounds using one $0\le a_J<1$. The [criterion comparison](../AHT/Applications/Engel/Penalized.lean) bounds $(1-a_J)(\widehat Q_J-\widehat D_J)$ by $U_J-L_J$. Monotonicity of the chi-square tail gives the dimensionwise lower bound. The [Bonferroni calculation](../AHT/Applications/Engel/Penalized.lean) takes the minimum over the retained grid.

[The annual bound](../AHT/Applications/Engel/AnnualPenalty.lean) takes the feasible trial point, coverage of all admissible coefficients and the representation of the penalty in the supplied coordinates as hypotheses. The cap $U_J$ controls the fitted cost in both cases of the selection rule. The tolerance in Appendix H is prespecified for this finite-sample comparison. Proposition C.1 uses a gap of $C/n$ for its asymptotic conclusion.

### Bounds without regularization

* `Quantile.unpenalized_minimum` proves attainment on every nonempty sieve because only finitely many indicator vectors are possible.
* `Fitted`, `Diagonal` and `QuantileP` use the binary squared score identity to derive the simple bound and the exact median formula. For any regression coefficient vector, apply Cauchy–Schwarz with annual sample sizes to the fitted term and take the smaller of the two possible residual values. Combine these terms and take the maximum with the simple bound. `Quantile.pvalue_lower` uses 8J degrees of freedom for every 0 < τ < 1.
* `Tail` uses atomlessness of the Gamma law to identify the right tail and equates a statistic at or above the critical value with a p-value at or below the level. `Bonferroni` allows any nonempty realization of the random grid. `lower` combines the bounds across dimensions. `adjusted_reject` connects the adjusted minimum p-value to the Bonferroni critical values. Feasibility of the numerical trial requires separate verification.

### Numerical inputs

The [annual bound](../AHT/Applications/Engel/AnnualPenalty.lean#L62) takes the sample, candidate fits and coefficient covers as inputs. Its conclusion depends on feasibility and coverage. The proof does not run the numerical optimization.
