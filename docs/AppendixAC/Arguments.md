# Lower bounds, common sieves and regularization

[Overview](Review.md) · [Results by number](../Results.md)

[Examples and entropy](#examples-and-entropy) · [Moment matching](#moment-matching) · [The three experiments](#the-three-experiments) · [Lemma A.3](#lemma-a3-the-boundary-rate) · [Lemma A.4](#lemma-a4-the-dense-rate) · [Lemma A.5](#lemma-a5-the-threshold-rate) · [Theorem 3.1](#theorem-31) · [Proposition A.1](#proposition-a1) · [Proposition C.1](#proposition-c1)

Each step links to the Lean modules that prove it. Italicized links indicate an equivalent formulation, such as a change of coordinates.

## Examples and entropy

The examples identify a baseline and a local perturbation for each restriction. The entropy estimates concern the class of candidate functions used in the upper bound.

### The testing problem

1. One observation has the specified law, and a sample of size n has its n-fold product law. The two worst-case errors may be attained under different laws. The proof first treats tests taking values in [0,1] and then restricts attention to binary tests. *[Core.Testing](../../AHT/Core/Testing.lean) · [LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean)*

### Shape restrictions

1. Sobolev embedding gives a continuous representative for p_x>d_x/2. The shape restriction requires one derivative for monotonicity and Slutsky and two for convexity and supermodularity. [Examples.Models](../../AHT/Examples/Models.lean) · [Examples.ShapeClass](../../AHT/Examples/ShapeClass.lean)

2. Use pointwise nonnegativity and weak derivatives of order r≤⌊p_x⌋ elsewhere. Convexity is coordinatewise. Mixed derivatives encode supermodularity. *[Examples.Weak.Restriction](../../AHT/Examples/Weak/Restriction.lean) · [Examples.Weak.Curvature](../../AHT/Examples/Weak/Curvature.lean)*

3. For $t>0$, differentiate $\chi(t)=\int_0^t(t-u)e^{-1/u}\,du$ twice. The function and its first two derivatives are positive on this half-line and vanish for $t\leq 0$. Separate rectangles by the coordinate sum and reverse the sign for Slutsky. [Examples.Baseline](../../AHT/Examples/Baseline.lean) · [Examples.Regions](../../AHT/Examples/Regions.lean)

4. Localize the nonnegative perturbation to a compact subrectangle with positive derivative margins. Two nonpositive partial derivatives suffice for Slutsky. [Examples.ShapeExtension](../../AHT/Examples/ShapeExtension.lean) · [Examples.Perturbation](../../AHT/Examples/Perturbation.lean)

5. Zero extension bounds the Sobolev norm. Choose c_loc below the remaining ball radius. The baseline vanishes on D. [Examples.ShapePrimitives](../../AHT/Examples/ShapePrimitives.lean) · [Examples.ShapeBall](../../AHT/Examples/ShapeBall.lean)

### Derivative inequalities

1. The normalizer is positive. Integration by parts gives a negative test for nonnegativity, first derivatives for monotonicity and negative second derivatives for convexity and supermodularity. *[Examples.TestFunctions](../../AHT/Examples/TestFunctions.lean) · [Examples.LinearShapes](../../AHT/Examples/LinearShapes.lean)*

2. Compact support removes boundary terms. Nonpositive pairings under the null give separation δ∫v²/‖v‖∞ with δ₀=1. [Examples.Separation](../../AHT/Examples/Separation.lean) · [Examples.ShapeGeometry](../../AHT/Examples/ShapeGeometry.lean)

3. Use e^(x₂−x₁)v. Since d_x≥2 implies p_x>1, bounded continuous representatives admit the weak exponential chain rule. *[Examples.Slutsky](../../AHT/Examples/Slutsky.lean) · [Examples.ChainLimit](../../AHT/Examples/ChainLimit.lean)*

4. Differentiating the weight negates it. The first integral equals δ/2 times the weighted integral of v². The second integrates a compactly supported derivative to zero. [Examples.SlutskyIBP](../../AHT/Examples/SlutskyIBP.lean)

5. Transfer derivatives to the test function. Uniform bounds on φ and δv give one Lipschitz constant for the exponential and an L¹ gap for 0&lt;δ≤1. [Examples.Slutsky](../../AHT/Examples/Slutsky.lean) · [Examples.ShapePrimitives](../../AHT/Examples/ShapePrimitives.lean)

### Additive functions

1. Order the possibly overlapping nonempty proper blocks by placing a largest block first. Take the zero baseline. [Examples.Models](../../AHT/Examples/Models.lean) · [Examples.Additive](../../AHT/Examples/Additive.lean)

2. A smooth cutoff on the remaining coordinates and a Fourier weight bound control the extension. The perturbation vanishes on the other rectangle. *[Examples.AdditiveBall](../../AHT/Examples/AdditiveBall.lean) · [Examples.ZeroBall](../../AHT/Examples/ZeroBall.lean)*

3. Each additive component omits a coordinate. Pairing subsets cancels its contribution pointwise without requiring componentwise integrability. [Examples.Additive](../../AHT/Examples/Additive.lean) · [Examples.AdditiveTests](../../AHT/Examples/AdditiveTests.lean)

4. Integrate mixed evaluations of the continuous sum φ. Every proper subset leaves a zero-mean factor, so the full-coordinate integral also vanishes. [Examples.AdditiveIntegral](../../AHT/Examples/AdditiveIntegral.lean) · [Examples.AdditiveSeparation](../../AHT/Examples/AdditiveSeparation.lean)

5. The normalized tensor test annihilates additive functions. The gap δ∫v²/‖v‖∞ requires no nearest point. [Examples.AdditiveGeometry](../../AHT/Examples/AdditiveGeometry.lean) · [Examples.Separation](../../AHT/Examples/Separation.lean)

### Partially linear functions

1. Use two nonempty blocks and β=0. Separation on the first block suffices, with m=d_R&lt;d_x. [Examples.Models](../../AHT/Examples/Models.lean) · [Examples.Partial](../../AHT/Examples/Partial.lean)

2. Anchor the first block at z. Differencing removes the linear second block. One centered factor per block gives both cancellations, or apply Fubini in both orders. *[Examples.OtherGeometry](../../AHT/Examples/OtherGeometry.lean) · [Examples.AdditiveIntegral](../../AHT/Examples/AdditiveIntegral.lean) · [Examples.Partial](../../AHT/Examples/Partial.lean)*

### Permutation symmetry

1. The finite permutation group preserves the support. The second local condition uses a nonidentity element. [Examples.PermutationModel](../../AHT/Examples/PermutationModel.lean)

2. Choose an interior point with distinct coordinates and disjoint images of a small neighborhood. Permutations preserve Sobolev norms. Divide the radius by the group order. *[Examples.Permutation](../../AHT/Examples/Permutation.lean) · [Examples.PermutationFourier](../../AHT/Examples/PermutationFourier.lean)*

3. Integrate over disjoint D₀ and G₀D₀. Volume invariance and the triangle inequality give δ even for disconnected D. [Examples.OtherGeometry](../../AHT/Examples/OtherGeometry.lean) · [Examples.Permutation](../../AHT/Examples/Permutation.lean)

### Single-index functions

1. For d_x≥2, fix the first coordinate direction. Extend g to the index interval and control the H^{p_x} norm by a cutoff. [Examples.Models](../../AHT/Examples/Models.lean) · [Examples.ZeroPrimitives](../../AHT/Examples/ZeroPrimitives.lean)

2. Choose a perpendicular unit vector for each β. Translating the ball by 3r keeps distances between 2r and 4r inside D and separates the balls. [Examples.SingleIndex](../../AHT/Examples/SingleIndex.lean)

3. The paired index values coincide. A fixed bump, translation invariance and the triangle inequality yield a gap δ after taking the infimum. [Examples.SingleIndex](../../AHT/Examples/SingleIndex.lean) · [Examples.Transport](../../AHT/Examples/Transport.lean)

### Brackets for additive functions

1. **Scope.** The entropy argument assumes a nondegenerate closed box. Affine scaling changes constants only. Pointwise measurability and p_R/d_R≥3/4 remain separate conditions. [Examples.Box.Classes](../../AHT/Examples/Box/Classes.lean) · [Examples.Box.Transfer](../../AHT/Examples/Box/Transfer.lean)

2. Double subset summation and the binomial identity recover the function. Differences above the largest block dimension vanish, including the intercept contribution. [Examples.Additive](../../AHT/Examples/Additive.lean)

3. Average the decomposition over the anchor distribution. For each T, use the same bracket each time the corresponding average appears. [Examples.AdditiveAverage](../../AHT/Examples/AdditiveAverage.lean) · [Examples.Additive](../../AHT/Examples/Additive.lean)

4. Use a smooth product probability density on the cube for the anchor average. Plancherel and Cauchy–Schwarz preserve order p_x in the remaining coordinates. Bound the constant for empty T separately. *[Examples.WeightedAverage](../../AHT/Examples/WeightedAverage.lean) · [Examples.CubeMarginal](../../AHT/Examples/CubeMarginal.lean)*

5. For |T|≤d_R and p_x>|T|/2 use Nickl–Pötscher. Reverse endpoints for negative signs. At most 3^d occurrences give total width ≤ε. [Examples.BallEntropy](../../AHT/Examples/BallEntropy.lean) · [Examples.Entropy](../../AHT/Examples/Entropy.lean)

6. Use one bracket of width ε/3^d_x per subset T. Sum the log count for the constant and the separate powers |T|/p_x before bounding the total by Cε^(−d_R/p_x). [Examples.AdditiveAverage](../../AHT/Examples/AdditiveAverage.lean) · [Examples.Coding](../../AHT/Examples/Coding.lean) · [Examples.Marginal](../../AHT/Examples/Marginal.lean)

### Brackets for single-index functions

1. Normalize the index at a vertex by ‖β‖₁≥1. For 0&lt;γ&lt;min(1,p_x−d_x/2), direction and link errors of ε/4 each give brackets of width ε. [Examples.Direction](../../AHT/Examples/Direction.lean) · [Examples.Link](../../AHT/Examples/Link.lean)

2. Use a dyadic grid at each endpoint. Use zero on small shells and univariate Sobolev covers on large shells. Count the endpoint choices once. [Examples.Dyadic](../../AHT/Examples/Dyadic.lean) · [Examples.LinkEntropy](../../AHT/Examples/LinkEntropy.lean)

3. The endpoint log counts and a geometric sum give Cε^(−1/p_x) for fixed γ>0. Constants can depend on γ. [Examples.LinkEntropy](../../AHT/Examples/LinkEntropy.lean) · [Examples.Dyadic](../../AHT/Examples/Dyadic.lean)

4. A transverse radius δ/2 stays inside the box. The absolute Jacobian is ‖β‖₁≥1. Averaging retains order p_x uniformly in β. *[Examples.PlaneAverage](../../AHT/Examples/PlaneAverage.lean) · [Examples.Shear](../../AHT/Examples/Shear.lean)*

5. Rescale the high frequencies, bound evaluation at the center by Sobolev embedding and multiply the centered increment by χ. The norm retains δ^(p_x−d_x/2). [Examples.HighScale](../../AHT/Examples/HighScale.lean) · [Examples.Localization](../../AHT/Examples/Localization.lean) · [Examples.Cutoff](../../AHT/Examples/Cutoff.lean) · [Examples.Increment](../../AHT/Examples/Increment.lean)

6. Apply Cauchy–Schwarz with squared weight ‖ξ‖^(2γ)/(1+‖ξ‖²)^p_x. Its integral is finite for p_x−γ>d_x/2. Combine both frequency ranges at both endpoints. [Examples.Frequencies](../../AHT/Examples/Frequencies.lean) · [Examples.LowScale](../../AHT/Examples/LowScale.lean) · [Examples.RescaledLink](../../AHT/Examples/RescaledLink.lean)

## Moment matching

The priors in Lemmas A.1 and A.2 enter different experiments. The first construction puts mass on one side of the boundary. The second uses symmetry to compare absolute moments.

### Lemma A.1. One-sided priors

1. For every integer L≥1 take Δ=1/(4L²). Derive finite support, the negative atom location and moment matching through L. [LowerBound.Priors](../../AHT/LowerBound/Priors.lean)

2. Increasing interpolation nodes give signs (−1)^j. The constant polynomial gives equal masses M_L before normalization, preserving the zeroth moment. [LowerBound.Interpolation](../../AHT/LowerBound/Interpolation.lean) · [LowerBound.Priors](../../AHT/LowerBound/Priors.lean)

3. Chebyshev values match the weight signs. Since cosh(1/L)≥1+1/(2L²), the absolute weights sum to at most cosh 1 and the negative mass is ≥2/(1+cosh 1)>1/2. [LowerBound.Interpolation](../../AHT/LowerBound/Interpolation.lean) · [LowerBound.Priors](../../AHT/LowerBound/Priors.lean)

### Lemma A.2. Symmetric priors

1. **Scope.** Fix comparison constants for large even L. The Cai–Low input supplies symmetric finite laws and a positive Bernstein limit. Order the laws for a positive absolute moment gap. [LowerBound.SymmetricPriors](../../AHT/LowerBound/SymmetricPriors.lean)

2. Keep half each law and add 1/4 at each of ±1. Moments still match, absolute means are ≥1/2 and the halved gap has order L⁻¹. [LowerBound.SymmetricPriors](../../AHT/LowerBound/SymmetricPriors.lean)

## The three experiments

The constructions share the same cells, instruments and response law. The priors and the scaling of the perturbation determine which term of the lower bound each experiment yields.

### Rates and prescribed bounds

1. The three experiments share the primitive class. Bound the risk for randomized measurable tests on the full sample. *[LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean)*

2. For finite p_R put s=p_R/d_R and w=p_w/d_w. Use max(s,w) and (log n)⁻². Randomized risk tends to one at a fixed positive separation constant. [LowerBound.Three](../../AHT/LowerBound/Three.lean) · [Main.Lower](../../AHT/Main/Lower.lean)

3. For each 0&lt;γ&lt;1 choose c_γ>0 before taking the liminf. Risk exceeds γ without finite local smoothness. [LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean) · [Main.Lower](../../AHT/Main/Lower.lean)

4. For finite p_R, Lemma A.2 yields risk tending to one at (n/log n)^(−s/(s+1))/log n. [LowerBound.Three](../../AHT/LowerBound/Three.lean) · [Main.Lower](../../AHT/Main/Lower.lean)

5. Choose B above the uniform envelope. Two uniform tails have density ≤λ and CDF τ between them. Scale moments by λ with λ(C+1) below both prescribed bounds. *[LowerBound.ReplacementDensity](../../AHT/LowerBound/ReplacementDensity.lean) · [LowerBound.ReplacementMoment](../../AHT/LowerBound/ReplacementMoment.lean)*

6. Apply a parameter-free Markov kernel independently to each observation. Pulling back tests preserves both errors law by law and scales separation by λ. [LowerBound.Randomization](../../AHT/LowerBound/Randomization.lean) · [LowerBound.PrescribedBounds](../../AHT/LowerBound/PrescribedBounds.lean)

### Cells on the two supports

1. Shrink both interior blocks for finite smoothness. Infinite smoothness needs only a rectangle outside D. The empty block has volume one. *[LowerBound.StructuralDomain](../../AHT/LowerBound/StructuralDomain.lean) · [LowerBound.Domains](../../AHT/LowerBound/Domains.lean)*

2. The exponential formula on (1/4,3/4) and zero elsewhere equal the smooth glue. Establish support, peak, symmetry and positive mass of β_m for m=d_R or d_x. [LowerBound.Bumps](../../AHT/LowerBound/Bumps.lean) · [LowerBound.Profiles](../../AHT/LowerBound/Profiles.lean)

3. Use 2^(m d_w ℓ) cells in each space. Each axis has an integral count and ℓ≥1 gives even pairing with a fixed grid ratio. *[LowerBound.Tiling](../../AHT/LowerBound/Tiling.lean) · [LowerBound.Cells](../../AHT/LowerBound/Cells.lean)*

4. Equal volumes and disjoint closures cancel signed integrals. The first profile occupies 1/16 of the cell width. [LowerBound.Subcells](../../AHT/LowerBound/Subcells.lean) · [LowerBound.Blocks](../../AHT/LowerBound/Blocks.lean)

5. Normalize by volume, including unused coordinates. Local integrals are 1/J and the auxiliary integral is one. *[LowerBound.Tiling](../../AHT/LowerBound/Tiling.lean) · [LowerBound.Structural](../../AHT/LowerBound/Structural.lean)*

6. **Scope.** The explicit cell locations give disjoint projections. Integration over the cells gives the required masses. [LowerBound.Cells](../../AHT/LowerBound/Cells.lean) · [LowerBound.Subcells](../../AHT/LowerBound/Subcells.lean)

### Instruments and Sobolev bounds

1. The odd profile is antisymmetric with positive denominator. Reserve disjoint interior cubes for cells and the auxiliary direction. [LowerBound.Instruments](../../AHT/LowerBound/Instruments.lean) · [LowerBound.Profiles](../../AHT/LowerBound/Profiles.lean)

2. Under uniform W, signed instruments are centered with unit norm. Disjointness and parity eliminate cross terms. [LowerBound.Instruments](../../AHT/LowerBound/Instruments.lean) · [LowerBound.Uniform](../../AHT/LowerBound/Uniform.lean)

3. Nonnegative instruments have squared norm ≤1/J. Bound each signed one by C_b√J times its nonnegative counterpart, omitting √J for the auxiliary direction. *[LowerBound.Instruments](../../AHT/LowerBound/Instruments.lean) · [LowerBound.CoefficientBounds](../../AHT/LowerBound/CoefficientBounds.lean)*

4. Order-k derivative energy scales as J^(2k/m−1). Sum squared norms on disjoint supports at integer orders. [LowerBound.DerivativeScaling](../../AHT/LowerBound/DerivativeScaling.lean) · [LowerBound.SobolevSum](../../AHT/LowerBound/SobolevSum.lean)

5. Interpolate between ⌊p⌋ and ⌊p⌋+1 and lift to all coordinates. The bound C J^(p/m)max|a_j| includes integer orders. [LowerBound.SobolevScaling](../../AHT/LowerBound/SobolevScaling.lean) · [LowerBound.FourierRestriction](../../AHT/LowerBound/FourierRestriction.lean)

6. Only one cell contributes per point. The C^r cost J^(r/m) allows the same small constant even for integer r=p_R. [LowerBound.DerivativeSup](../../AHT/LowerBound/DerivativeSup.lean) · [LowerBound.LocalBudget](../../AHT/LowerBound/LocalBudget.lean)

### Design density and score

1. Use the maximum coefficient for ordinary instruments and the Euclidean norm for signed ones to account for their √J normalization. [LowerBound.InstrumentSobolev](../../AHT/LowerBound/InstrumentSobolev.lean)

2. With c₀C_b≤1/8 and ν≤1/4, absorption gives p≥1−ν/2+3νJb_j/8≥7/8. *[LowerBound.Design](../../AHT/LowerBound/Design.lean) · [LowerBound.ConditionalDesign](../../AHT/LowerBound/ConditionalDesign.lean)*

3. Equal means, zero signed means and equal cell volumes give both marginals. Divide by both support volumes. The relative density equals one on C₂ and D. [LowerBound.Design](../../AHT/LowerBound/Design.lean) · [LowerBound.ConditionalDesign](../../AHT/LowerBound/ConditionalDesign.lean)

4. The capped part and remainder are 1-Lipschitz and sum to the absolute deviation. Choose M>‖v‖∞. [LowerBound.Response](../../AHT/LowerBound/Response.lean)

5. Separate D, E_{j,1}, the auxiliary region and the complement. Only D uses both signed instruments in the slope. *[LowerBound.Response](../../AHT/LowerBound/Response.lean) · [LowerBound.Slope](../../AHT/LowerBound/Slope.lean)*

6. The clipped branch has slopes in [0,1]. On D the perturbation changes the slope by at most 5/32 for ν≤1/4, so slopes lie in [3/4,5/4]. [LowerBound.Slope](../../AHT/LowerBound/Slope.lean) · [LowerBound.Response](../../AHT/LowerBound/Response.lean)

### Conditional response law

1. B and C_H are independent of dimension, Δ and ν. Divide by |X| conditional on W and reserve both tail margins via c_τ. *[LowerBound.Response](../../AHT/LowerBound/Response.lean) · [LowerBound.UniformRegular](../../AHT/LowerBound/UniformRegular.lean)*

2. The central CDF equals τ plus the centered deviation. Unit-length tails carry the left endpoint CDF and right endpoint survival probability. *[LowerBound.Density](../../AHT/LowerBound/Density.lean) · [LowerBound.Kernels](../../AHT/LowerBound/Kernels.lean)*

3. Choose measurable derivatives at the knots of the piecewise absolutely continuous CDF. The density integrates to one and the conditional moment vanishes at h. [LowerBound.Density](../../AHT/LowerBound/Density.lean) · [LowerBound.Identification](../../AHT/LowerBound/Identification.lean)

4. Only E_{j,1} contributes to a_j. The coefficients c₀ν(Ja_j+a_cap)/√J and c₀a_rem include the contribution from D. [LowerBound.Expansion](../../AHT/LowerBound/Expansion.lean) · [LowerBound.CoefficientBounds](../../AHT/LowerBound/CoefficientBounds.lean)

5. Use a_j=O(δ/J), cap O(δ) and remainder O(1). Signed coefficient norm and ordinary maximum are O(νδ). [LowerBound.MomentRegular](../../AHT/LowerBound/MomentRegular.lean) · [LowerBound.InstrumentSobolev](../../AHT/LowerBound/InstrumentSobolev.lean)

6. Extend constants by a smooth cutoff on the bounded domain. The auxiliary instrument is fixed. Differencing candidates requires bounded νδJ^w. *[LowerBound.OriginalRegular](../../AHT/LowerBound/OriginalRegular.lean) · [LowerBound.SobolevMinimax](../../AHT/LowerBound/SobolevMinimax.lean)*

### Separation from the null

1. If Δδ≤δ₀ and the structural solution has the prescribed shift on D, every null candidate satisfies a_cap+a_rem≥c_DΔδ. [LowerBound.Separation](../../AHT/LowerBound/Separation.lean)

2. Centered orthonormal directions remove constants and ordinary instruments. Where a_j(h)=0 the candidate coefficients are nonnegative. The auxiliary direction retains the remainder. [LowerBound.Separation](../../AHT/LowerBound/Separation.lean) · [LowerBound.Distance](../../AHT/LowerBound/Distance.lean)

3. At least J/4 zero coordinates give ν²a_cap²/4+a_rem²≥ν²(a_cap+a_rem)²/8 by Bessel. Scale by c_τc₀/|X| and take the infimum over H₀. *[LowerBound.Distance](../../AHT/LowerBound/Distance.lean) · [LowerBound.Separation](../../AHT/LowerBound/Separation.lean)*

## Lemma A.3. The boundary rate

Compare mixtures one coordinate at a time. Moment matching removes the low-order terms, and a bound on the number of zero coordinates gives separation.

### The boundary experiment

1. Set s=p_R/d_R, w=p_w/d_w, δ=a₀J^(−s) and ν=J^(−(w−s)₊)/4 at the lower-bound resolution. Then νδJ^w≤a₀/4. *[LowerBound.BoundaryChoices](../../AHT/LowerBound/BoundaryChoices.lean) · [LowerBound.OriginalRegular](../../AHT/LowerBound/OriginalRegular.lean)*

2. Use [0,1] and [−Δ,1] with Δ=1/(4L²). Shifts lie in [0,5/4]. Since |∫v|≤1 the second auxiliary coefficient lies in [3/2,13/4]. [LowerBound.BoundaryFamily](../../AHT/LowerBound/BoundaryFamily.lean) · [LowerBound.CoefficientBounds](../../AHT/LowerBound/CoefficientBounds.lean)

3. Bound the coefficients by 5/4 and 13/4 on their respective scales. Combine the Sobolev and derivative estimates for r≤p_R and choose the amplitude by taking the minimum of the four constraints. [LowerBound.Regional](../../AHT/LowerBound/Regional.lean) · [LowerBound.LocalBudget](../../AHT/LowerBound/LocalBudget.lean) · [LowerBound.StructuralSobolev](../../AHT/LowerBound/StructuralSobolev.lean) · [LowerBound.LocalAttain](../../AHT/LowerBound/LocalAttain.lean)

4. Add Δδv only under the alternative. Use the interior margin and Δδ≤δ₀. Apply the local condition only to nonnegative smooth perturbations. [LowerBound.LocalAttain](../../AHT/LowerBound/LocalAttain.lean) · [LowerBound.StructuralClass](../../AHT/LowerBound/StructuralClass.lean)

5. Integrate separately on the main block, auxiliary block and D. The cap preserves the main coefficients. Thus a_j=δ(θ_j+iΔ)/J, a_cap=(1−i)Δδ and a_rem=0. [LowerBound.CoefficientBounds](../../AHT/LowerBound/CoefficientBounds.lean) · [LowerBound.BoundaryFamily](../../AHT/LowerBound/BoundaryFamily.lean)

6. The integral is 3δ. Even coefficients center θ_j and odd coefficients equal θ_j+Δ in both families. Equal laws at common parameters allow multiple solutions. [LowerBound.BoundaryFamily](../../AHT/LowerBound/BoundaryFamily.lean) · [LowerBound.Coordinates](../../AHT/LowerBound/Coordinates.lean)

### Comparing the product priors

1. Draw the entire parameter vector once, then n independent observations. Mix the product laws. [LowerBound.ProductPrior](../../AHT/LowerBound/ProductPrior.lean) · [LowerBound.BoundaryRisk](../../AHT/LowerBound/BoundaryRisk.lean)

2. Telescope the product priors. Sum the coordinate suprema over the coefficient box and randomized tests before taking a common bound. [LowerBound.ProductPrior](../../AHT/LowerBound/ProductPrior.lean) · [LowerBound.BoundaryRisk](../../AHT/LowerBound/BoundaryRisk.lean)

3. Use the law with the coordinate set to zero. Common central densities and positive tail weights give domination. Half the L² norm of the density difference bounds TV. *[LowerBound.CoordinateTest](../../AHT/LowerBound/CoordinateTest.lean) · [LowerBound.Likelihood](../../AHT/LowerBound/Likelihood.lean)*

4. The mean shifts by t/J. Opposite tails give f₊−f₋. Cancel the common design density, set U=0 on null sets and multiply ratios ∏(1+tU_i). [LowerBound.CoordinateMoment](../../AHT/LowerBound/CoordinateMoment.lean) · [LowerBound.ProductLikelihood](../../AHT/LowerBound/ProductLikelihood.lean)

5. The tails cancel in expectation. Orthogonality gives centered energy (1−1/J)‖b_j‖²≤1/J. *[LowerBound.CoordinateNorm](../../AHT/LowerBound/CoordinateNorm.lean) · [LowerBound.CoordinateMoment](../../AHT/LowerBound/CoordinateMoment.lean)*

6. Use c_τ/|X|≤min(τ,1−τ)/8 and c₀≤1/8. The coordinate second moment is at most ν²δ²/(32J). *[LowerBound.CoordinateNorm](../../AHT/LowerBound/CoordinateNorm.lean) · [LowerBound.CoordinateMoment](../../AHT/LowerBound/CoordinateMoment.lean)*

### The second moment

1. Integrate over two parameter copies. Independence gives an nth power. Terms through L cancel, including the constant. Squared moment gaps are ≤4. [LowerBound.MixtureMoment](../../AHT/LowerBound/MixtureMoment.lean) · [LowerBound.Expansion](../../AHT/LowerBound/Expansion.lean)

2. Use the binomial bound n^k/k! and retain the series in nν²δ²/(32J). Center the test at 1/2 and take the square root before summing the coordinate bounds. [LowerBound.CoordinateTest](../../AHT/LowerBound/CoordinateTest.lean) · [LowerBound.MixtureMoment](../../AHT/LowerBound/MixtureMoment.lean) · [LowerBound.BoundaryRisk](../../AHT/LowerBound/BoundaryRisk.lean)

3. Round up to an admissible J of order (n/log n)^(1/(2max(s,w)+1)). Take L=⌈4log n⌉. Rounding affects constants only. *[LowerBound.BoundaryResolution](../../AHT/LowerBound/BoundaryResolution.lean) · [LowerBound.Resolution](../../AHT/LowerBound/Resolution.lean)*

4. Use nν²δ²/(32J)≤(log n)/32≤L/(16e). For k≥L+1 factor out (16e)^(−L−1) and sum the remaining series to e^L. [LowerBound.BoundaryResolution](../../AHT/LowerBound/BoundaryResolution.lean) · [LowerBound.MixtureMoment](../../AHT/LowerBound/MixtureMoment.lean)

### Counting the principal atoms

1. TV≤J16^(−(L+1)/2)≤Jn^(−2) and eventually J≤n. [LowerBound.BoundaryLimit](../../AHT/LowerBound/BoundaryLimit.lean) · [LowerBound.BoundaryRisk](../../AHT/LowerBound/BoundaryRisk.lean)

2. For r=p_\*−1/4 the one-sided Hoeffding bound is exp(−2Jr²)≤exp(−J/8) since p_\*≥1/2. A count of J/4 zeros suffices. [LowerBound.AtomCount](../../AHT/LowerBound/AtomCount.lean) · [LowerBound.PriorConcentration](../../AHT/LowerBound/PriorConcentration.lean)

3. Use both sides of the grid comparison and L≍log n to bound the separation above and below by constant multiples of the boundary rate. [LowerBound.BoundaryResolution](../../AHT/LowerBound/BoundaryResolution.lean) · [LowerBound.BoundaryLimit](../../AHT/LowerBound/BoundaryLimit.lean) · [LowerBound.Separation](../../AHT/LowerBound/Separation.lean)

4. Charge only the alternative bad event. Every randomized risk is ≥1−TV−Pr(bad). The zero test gives one. Fix constants before minimizing. [LowerBound.BoundaryRisk](../../AHT/LowerBound/BoundaryRisk.lean) · [LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean)

## Lemma A.4. The dense rate

The dense alternatives use the full structural dimension and remain available at infinite smoothness.

### Dense alternatives

1. Use local condition (ii) alone with m=d_x, u=p_x/d_x, δ=ηJ^(−u), Δ=1 and ν=J^(−(w−u))/4, allowing w=u. [LowerBound.DenseChoices](../../AHT/LowerBound/DenseChoices.lean) · [LowerBound.DenseResolution](../../AHT/LowerBound/DenseResolution.lean)

2. Paired signs give coefficients 0 and 2 and auxiliary magnitude ≤2. Choose η₀ from the interior margin. The alternative need not satisfy the null. [LowerBound.DenseAttain](../../AHT/LowerBound/DenseAttain.lean) · [LowerBound.DenseSigns](../../AHT/LowerBound/DenseSigns.lean)

3. The cap is δ at baseline and zero under the alternative. Each pair averages one. The auxiliary term and v cancel the constant shift, yielding the signed parity coefficients. *[LowerBound.DenseLaw](../../AHT/LowerBound/DenseLaw.lean) · [LowerBound.DenseAttain](../../AHT/LowerBound/DenseAttain.lean)*

4. Each pair gives one zero. J/2≥J/4 suffices for every sign vector. [LowerBound.DenseAttain](../../AHT/LowerBound/DenseAttain.lean) · [LowerBound.Separation](../../AHT/LowerBound/Separation.lean)

5. Mix uniformly over J/2 independent pairs against the sample law at h_★. Use TV≤√χ²/2. *[LowerBound.DenseTest](../../AHT/LowerBound/DenseTest.lean) · [LowerBound.DenseRisk](../../AHT/LowerBound/DenseRisk.lean)*

6. Each d_k reverses sign across the tails and leaves the center unchanged. Set D=0 where the baseline density vanishes. Its conditional mean given X,W is zero. [LowerBound.DenseLaw](../../AHT/LowerBound/DenseLaw.lean) · [LowerBound.DenseMoment](../../AHT/LowerBound/DenseMoment.lean)

### The mixture bound

1. Disjoint pairs have zero cross terms. Likelihood ratios guarantee a nonnegative product expectation without independence across pairs within one observation. *[LowerBound.DenseMoment](../../AHT/LowerBound/DenseMoment.lean) · [LowerBound.DensePair](../../AHT/LowerBound/DensePair.lean)*

2. Apply 1+x≤exp(x) before taking the nth power. Products of independent sign copies remain independent symmetric signs. Use cosh(u)≤exp(u²/2). [LowerBound.DensePair](../../AHT/LowerBound/DensePair.lean) · [LowerBound.DenseTest](../../AHT/LowerBound/DenseTest.lean)

3. Uniform lower bounds on both tail weights and unit integrals of f₊ and f₋ give a common conditional second moment bound. *[LowerBound.DenseMoment](../../AHT/LowerBound/DenseMoment.lean) · [LowerBound.DenseLaw](../../AHT/LowerBound/DenseLaw.lean)*

4. Compute the paired energy by orthogonality of the even and odd bumps. The two squared contributions give the factor 1/2+2c₀². [LowerBound.DensePair](../../AHT/LowerBound/DensePair.lean) · [LowerBound.DenseLaw](../../AHT/LowerBound/DenseLaw.lean)

5. Square each second moment and sum over J/2 pairs. The exponent is O(n²ν⁴δ⁴/J). [LowerBound.DenseTest](../../AHT/LowerBound/DenseTest.lean) · [LowerBound.DenseLimit](../../AHT/LowerBound/DenseLimit.lean)

### Choice of separation constant

1. For J≥n^(2/(4w+1)) and νδ=ηJ^(−w)/4 the ratio in the exponent is ≤η⁴/256. [LowerBound.DenseResolution](../../AHT/LowerBound/DenseResolution.lean) · [LowerBound.DenseChoices](../../AHT/LowerBound/DenseChoices.lean)

2. Choose η independently of n using exp(C_tail² η⁴/256) to obtain TV≤(1−γ)/4. The uniform estimate C_tail≤1/32 applies across models. [LowerBound.DenseLimit](../../AHT/LowerBound/DenseLimit.lean) · [LowerBound.DenseResolution](../../AHT/LowerBound/DenseResolution.lean) · [LowerBound.DenseRisk](../../AHT/LowerBound/DenseRisk.lean)

3. The grid ratio 2^(d_x d_w) costs at most a factor 2^(−d_x p_w) in J^(−w). Separation is ≥2c_γ n^(−2w/(4w+1)). *[LowerBound.DenseResolution](../../AHT/LowerBound/DenseResolution.lean) · [LowerBound.DenseRisk](../../AHT/LowerBound/DenseRisk.lean)*

## Lemma A.5. The threshold rate

The absolute moment gap separates the priors. The likelihood comparison uses their matched ordinary moments.

### Threshold alternatives

1. Compare one null law with the mixture. Every test has risk ≥(3+γ)/4>γ. Minimize before taking the liminf. [LowerBound.DenseRisk](../../AHT/LowerBound/DenseRisk.lean) · [LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean)

2. For large even L, the absolute first moment gap Δ is of order 1/L and ≤1/2. Applying the geometric condition at h_★ gives c_D≤1 and c_L≥15/32. [LowerBound.ThresholdChoices](../../AHT/LowerBound/ThresholdChoices.lean) · [LowerBound.SymmetricPriors](../../AHT/LowerBound/SymmetricPriors.lean)

3. On the two good sets the mean absolute coefficient exceeds its target by at least c_DΔ/32 and (3/4+c_D/32)Δ, respectively. Both denominators are positive. [LowerBound.ThresholdCalibration](../../AHT/LowerBound/ThresholdCalibration.lean) · [LowerBound.ThresholdTrace](../../AHT/LowerBound/ThresholdTrace.lean)

4. Set a=δ_J. Even at θ=0, 1−r sgnθ lies in [0,2] and the auxiliary coefficient in [0,5]. Reserve local and structural margins for δ=aΔ/4≤η/8. [LowerBound.ThresholdTrace](../../AHT/LowerBound/ThresholdTrace.lean) · [LowerBound.LocalBudget](../../AHT/LowerBound/LocalBudget.lean)

5. Define laws for every vector with independent uniform X,W. The monotone 1-Lipschitz truncation leaves slopes in [0,9/8] after the signed perturbation. *[LowerBound.ThresholdModel](../../AHT/LowerBound/ThresholdModel.lean) · [LowerBound.ThresholdSlope](../../AHT/LowerBound/ThresholdSlope.lean)*

### The moment equation and separation

1. On good sets the blocks sum to 4a. Use θ sgnθ=|θ| and the D contribution (1−i)δ. Substitution for rT gives the common center 4a−c₀ac_L b₀^○. [LowerBound.ThresholdTrace](../../AHT/LowerBound/ThresholdTrace.lean) · [LowerBound.ThresholdIdentification](../../AHT/LowerBound/ThresholdIdentification.lean)

2. B covers the strip and both endpoint probabilities are interior. Keep the same center on bad sets without specifying a structural solution. *[LowerBound.ThresholdDensity](../../AHT/LowerBound/ThresholdDensity.lean) · [LowerBound.ThresholdSlope](../../AHT/LowerBound/ThresholdSlope.lean)*

3. Require the moment equation only on good sets. Candidate moments have uniformly bounded coefficients on the constant and fixed odd directions. [LowerBound.ThresholdRegular](../../AHT/LowerBound/ThresholdRegular.lean) · [LowerBound.ThresholdIdentification](../../AHT/LowerBound/ThresholdIdentification.lean)

4. The odd projection leaves c_DΔ(1/4−1/16−1/32)=5c_DΔ/32 after the center shift and good-set radius. *[LowerBound.ThresholdIdentification](../../AHT/LowerBound/ThresholdIdentification.lean) · [LowerBound.ThresholdCalibration](../../AHT/LowerBound/ThresholdCalibration.lean)*

5. Take the infimum over null candidates using the common margin to obtain separation of order aΔ. [LowerBound.ThresholdIdentification](../../AHT/LowerBound/ThresholdIdentification.lean) · [LowerBound.ThresholdRisk](../../AHT/LowerBound/ThresholdRisk.lean)

### Comparing likelihoods

1. Sum the separate suprema over tests and the other coefficients in the full box before bounding the variation of the product mixtures. [LowerBound.ProductPrior](../../AHT/LowerBound/ProductPrior.lean) · [LowerBound.ThresholdRisk](../../AHT/LowerBound/ThresholdRisk.lean)

2. The central derivative is a strip indicator. Both tail terms have negative sign and factor a b_j. The reference density is c_τ on the strip. Set the increment to zero at common zeros. [LowerBound.ThresholdDensity](../../AHT/LowerBound/ThresholdDensity.lean) · [LowerBound.ThresholdLikelihood](../../AHT/LowerBound/ThresholdLikelihood.lean)

3. Integrate the squared score conditionally on the design. The central strip contributes O(a/J) and the two tails contribute O(a²/J). [LowerBound.ThresholdMoment](../../AHT/LowerBound/ThresholdMoment.lean) · [LowerBound.ThresholdLikelihood](../../AHT/LowerBound/ThresholdLikelihood.lean)

4. Expand with two independent parameter copies. Matching through L leaves terms bounded by (Cna/J)^l/l!. [LowerBound.MixtureMoment](../../AHT/LowerBound/MixtureMoment.lean) · [LowerBound.Expansion](../../AHT/LowerBound/Expansion.lean)

5. Keep the exponential series in na/J after matching the moments. Take the square root and sum over coordinates before applying the sample size bound. [LowerBound.MixtureMoment](../../AHT/LowerBound/MixtureMoment.lean) · [LowerBound.CoordinateTest](../../AHT/LowerBound/CoordinateTest.lean) · [LowerBound.ThresholdRisk](../../AHT/LowerBound/ThresholdRisk.lean)

### Tail bounds and the rate

1. Take L=2⌈4log n⌉, s=p_R/d_R and Cη≤1. Round 16^(1/(s+1))(n/log n)^(1/(s+1)) up on the grid. Then Cnδ/J≤L/128≤L/(16e), eventually J≤n and TV≤n^(1−4log16). [LowerBound.ThresholdResolution](../../AHT/LowerBound/ThresholdResolution.lean) · [LowerBound.ThresholdLimit](../../AHT/LowerBound/ThresholdLimit.lean) · [LowerBound.ThresholdChoices](../../AHT/LowerBound/ThresholdChoices.lean)

2. Each two-sided Hoeffding bound is 2exp(−2J(c_DΔ/32)²). The total ≤4exp(−cJ/L²) vanishes since Δ≥a/L and L²/J→0. [LowerBound.PriorConcentration](../../AHT/LowerBound/PriorConcentration.lean) · [LowerBound.ThresholdRisk](../../AHT/LowerBound/ThresholdRisk.lean) · [LowerBound.ThresholdResolution](../../AHT/LowerBound/ThresholdResolution.lean) · [LowerBound.ThresholdLimit](../../AHT/LowerBound/ThresholdLimit.lean)

3. Subtract TV and both bad probabilities from one. Tests are independent of the parameter vector. The zero test gives the upper bound. [LowerBound.ThresholdRisk](../../AHT/LowerBound/ThresholdRisk.lean) · [LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean)

4. Bound a/L from both sides by fixed positive multiples of (n/log n)^(−s/(s+1))/log n. [LowerBound.ThresholdResolution](../../AHT/LowerBound/ThresholdResolution.lean) · [LowerBound.ThresholdLimit](../../AHT/LowerBound/ThresholdLimit.lean)

## Theorem 3.1

The [finite](../../AHT/Statements.lean#L39-L43) and [infinite](../../AHT/Statements.lean#L46-L49) smoothness cases use the same minimax risk.

### Combining experiments

1. For p_R=∞ retain only the dense rate with γ=α. This branch needs neither local condition (i) nor the matching priors. *[LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean) · [LowerBound.Combined](../../AHT/LowerBound/Combined.lean)*

2. For finite smoothness take the smallest constant and the largest rate at each n, breaking ties arbitrarily. A lower threshold enlarges the alternative. *[LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean) · [LowerBound.Combined](../../AHT/LowerBound/Combined.lean)*

3. Choose λ uniformly over the three families before α and n. Scaling preserves moment zeros. Pull back randomized tests at threshold λc. *[LowerBound.Replacement](../../AHT/LowerBound/Replacement.lean) · [LowerBound.PrescribedBounds](../../AHT/LowerBound/PrescribedBounds.lean)*

4. The common lower limit is at least (3+α)/4, which exceeds α. The maximizing rate can change with n. The lower bound for randomized tests applies to binary tests as well. *[LowerBound.FourierMinimax](../../AHT/LowerBound/FourierMinimax.lean) · [LowerBound.Randomization](../../AHT/LowerBound/Randomization.lean)*

## Proposition A.1

The [general construction](../../AHT/Statements.lean#L152-L157) fixes the bases before choosing the degree of ill-posedness. On [rectangles](../../AHT/Statements.lean#L160-L166) it uses the prescribed spline ordering.

### A common class of laws

1. Inherit the model and local conditions of Theorem 3.1. Distinguish η=d_R/p_R from the upper entropy exponent. Fix orders and tie rules, then bases, then a, model constants, α and tests. *[Common.Minimax](../../AHT/Common/Minimax.lean) · [Common.Support.Cases](../../AHT/Common/Support/Cases.lean)*

2. All experiments share supports and windows. Replacing Y preserves (X,W). Scale densities and Sobolev radii by λ. Only separation constants and grids depend on α. [Common.Support.Frame](../../AHT/Common/Support/Frame.lean) · [Common.Transfer](../../AHT/Common/Transfer.lean)

3. Mix in independent tail noise with probability 1−ω per observation. Equal W marginals preserve ω conditional on W. Conditioning on (X,W) can change it. [Common.Tail](../../AHT/Common/Tail.lean) · [Common.Posterior](../../AHT/Common/Posterior.lean)

4. The noise CDF equals τ throughout the candidate range. Moments scale by ω, preserving zeros and scaling infima. Combine λ and ω before taking the testing risk. *[Common.Moment](../../AHT/Common/Moment.lean) · [Common.Transfer](../../AHT/Common/Transfer.lean)*

### Coordinates and spline spaces

1. Rescale boxes coordinatewise. For general domains use affine maps on specified blocks and interlace binary digits on the normalized complement. Infinitely many zero digits ensure injectivity. The atomless CDF and quantile invert almost everywhere and restore mass. [Common.Support.Binary](../../AHT/Common/Support/Binary.lean) · [Common.Support.Iso](../../AHT/Common/Support/Iso.lean) · [Common.Support.Extend](../../AHT/Common/Support/Extend.lean) · [Common.Support.Rectangular](../../AHT/Common/Support/Rectangular.lean)

2. Population Grams equal I and the transposed cross matrix represents the compression. [Common.Support.Matrix](../../AHT/Common/Support/Matrix.lean) · [Common.Support.AllDimensions](../../AHT/Common/Support/AllDimensions.lean)

3. Full row rank identifies the span of V. The first infimum controls the minimum gain. The second controls projection onto the image without a decay factor. *[Common.Support.AllDimensions](../../AHT/Common/Support/AllDimensions.lean) · [Common.Geometry.Projection](../../AHT/Common/Geometry/Projection.lean)*

4. Enclose each prefix by complete levels below and through its terminal weight. Since j/2≤c(j)≤j, t has order N^(1/d). [Common.BRS.Weight](../../AHT/Common/BRS/Weight.lean) · [Common.BRS.Cutoff](../../AHT/Common/BRS/Cutoff.lean)

5. Bound the last weight jump and its O(t^(d−1)) remainder. For every ε>0 the upper and lower counts are at most (2+ε)N and at least (1/2−ε)N, uniformly over admissible orders. [Common.BRS.Jump](../../AHT/Common/BRS/Jump.lean) · [Common.BRS.Ratio](../../AHT/Common/BRS/Ratio.lean)

### The local transport

1. The design departs from independence only on structural cells away from the origin. The original operator annihilates centered functions supported near zero. The threshold design is independent. [Common.Support.Outside](../../AHT/Common/Support/Outside.lean) · [Common.Support.Original](../../AHT/Common/Support/Original.lean)

2. Choose L=2^b to match cell volumes in the two dimensions. Axis counts exceed the degrees and qd=bℓ. *[Common.Levels](../../AHT/Common/Levels.lean) · [Common.Spline.Band](../../AHT/Common/Spline/Band.lean)*

3. Cancel the highest right-hand coefficient with the endpoint truncated power. The remaining κ constraints, κ+1 polynomial tests and 2^j−1 interior knots allow 2^j>2κ. [Common.Spline.Detail](../../AHT/Common/Spline/Detail.lean) · [Common.Spline.Coarse](../../AHT/Common/Spline/Coarse.lean) · [Common.Spline.Dilation](../../AHT/Common/Spline/Dilation.lean)

4. Each direction occupies one weight level. Disjoint rings are orthogonal. D_a scales these directions by 2^(−aq) and fixes their complement. D₀ is the identity. [Common.BRS.Contrasts](../../AHT/Common/BRS/Contrasts.lean) · [Common.Geometry.Attenuation](../../AHT/Common/Geometry/Attenuation.lean)

### The ring operator and finite-rank correction

1. The symmetric ring kernel includes an atom of mass c. The product term integrates to zero and |E|‖φ‖∞² is bounded. The bound in [`ring_density`](../../scripts/AppendixAC.lean#L77) ensures positivity. Only marginal and conditional response densities are required. *[Common.Kernel.LocalMeasure](../../AHT/Common/Kernel/LocalMeasure.lean) · [Common.Kernel.OnRings](../../AHT/Common/Kernel/OnRings.lean) · [Common.Kernel.Transition](../../AHT/Common/Kernel/Transition.lean)*

2. Equal-volume tree pairing gives an almost everywhere invertible measure-preserving map. Symmetry yields UR_cD_a. Establish both bounds for UR_c and its adjoint with pairing independent of a and resolution. [Common.Pairing.CubeIso](../../AHT/Common/Pairing/CubeIso.lean) · [Common.Kernel.Push](../../AHT/Common/Kernel/Push.lean) · [Common.Walsh.Transport](../../AHT/Common/Walsh/Transport.lean)

3. The finite-rank correction preserves marginals. Invertibility at ξ=1 leaves finitely many polynomial roots to avoid. Use 2ξ&lt;β/2 to preserve large-block bounds. *[Common.Kernel.Correction](../../AHT/Common/Kernel/Correction.lean) · [Common.Geometry.Blend](../../AHT/Common/Geometry/Blend.lean)*

4. Choose ℓ₀ beyond J₀ and away from perturbations. Both T_\* and the original operator kill every damped direction, allowing D_a to factor on the right. [Common.Kernel.Diagonal](../../AHT/Common/Kernel/Diagonal.lean) · [Common.Support.Blended](../../AHT/Common/Support/Blended.lean) · [Common.Geometry.Invariant](../../AHT/Common/Geometry/Invariant.lean)

### Singular values and projections

1. Choose a common lower bound 2β₀ before 2ω&lt;β₀. Operator and adjoint perturbations are ≤2ω uniformly in family, n and α. [Common.Geometry.Repair](../../AHT/Common/Geometry/Repair.lean) · [Common.Geometry.Bounds](../../AHT/Common/Geometry/Bounds.lean)

2. At ties, D_a maps into X_J⁺. Use 2^(qd)≤CJ for the lower bound and the last complete direction for the upper bound. Absorb small J by contraction. *[Common.Geometry.Attenuation](../../AHT/Common/Geometry/Attenuation.lean) · [Common.BRS.Singular](../../AHT/Common/BRS/Singular.lean)*

3. X_J⁻ contains complete levels. Positive finite-dimensional multipliers map it onto itself. A bounded global inverse is unnecessary. [Common.Geometry.Invariant](../../AHT/Common/Geometry/Invariant.lean) · [Common.Geometry.Projection](../../AHT/Common/Geometry/Projection.lean)

4. Test v∈W_r⊆W_K against image vectors of norm ≤1. For small J, D_a fixes X_J. Use the square block and its adjoint for the two bounds. *[Common.Geometry.Compression](../../AHT/Common/Geometry/Compression.lean) · [Common.Geometry.Bounds](../../AHT/Common/Geometry/Bounds.lean)*

### Local polynomial dimensions

1. Take M₀≤J/L^ℓ&lt;LM₀. Exchange local and test sides for the reverse pairing. Test functions admit zero extension. [Common.Levels](../../AHT/Common/Levels.lean) · [Common.Pairing.LocalSpaces](../../AHT/Common/Pairing/LocalSpaces.lean)

2. The κth derivative is constant on each grid interval. Walsh functions span these step functions. Lower polynomials supply integration constants. *[Common.Pairing.WalshDigits](../../AHT/Common/Pairing/WalshDigits.lean) · [Common.Pairing.Primitive](../../AHT/Common/Pairing/Primitive.lean) · [Common.Walsh.Axis](../../AHT/Common/Walsh/Axis.lean)*

3. Coarse restrictions are polynomials and fine weights shift by q. When |D|≥κ, lower endpoint moments vanish. The first κ bits give a nonzero κth moment and recover constants. *[Common.Walsh.Restriction](../../AHT/Common/Walsh/Restriction.lean) · [Common.Walsh.Extension](../../AHT/Common/Walsh/Extension.lean) · [Common.Pairing.Mean](../../AHT/Common/Pairing/Mean.lean)*

4. Axis counts differ by 2^q. Coarse coordinates cost O(H^(d−1)). Removing sets with fewer than κ bits adds at most (1+log H)^(κ−1), still o(H^d). *[Common.BRS.Counts](../../AHT/Common/BRS/Counts.lean) · [Common.BRS.Sparse](../../AHT/Common/BRS/Sparse.lean)*

5. The ideal dimension ratio has liminf ≥10/4. Choose M₀ then J₀ for m′≥2m. Bounded H and fixed degrees leave finitely many space pairs. [Common.BRS.Relative](../../AHT/Common/BRS/Relative.lean) · [Common.BRS.Sizes](../../AHT/Common/BRS/Sizes.lean)

6. Deep rings in the origin block rescale identically. On other blocks Af is constant and R_cf stays in the free space. [Common.Pairing.RingCells](../../AHT/Common/Pairing/RingCells.lean) · [Common.Pairing.LocalProjection](../../AHT/Common/Pairing/LocalProjection.lean)

### The local Gram matrix

1. Fix orthonormal bases. Refine to polynomial cells and vary one subtree away from the origin per cell. [Common.Pairing.ChildCube](../../AHT/Common/Pairing/ChildCube.lean) · [Common.Pairing.FormExpansion](../../AHT/Common/Pairing/FormExpansion.lean)

2. Centering leaves an affine matrix with weight L^(−s−1). Ring averaging adds a factor c and the reverse map transposes each moment matrix. *[Common.Pairing.Centering](../../AHT/Common/Pairing/Centering.lean) · [Common.Pairing.MixedForms](../../AHT/Common/Pairing/MixedForms.lean)*

3. Retain every column, including the constant, and every test. E_I is the intersection of kernels outside I. Varying each active child spans the range of its transposed test map. [Common.Pairing.WalshRank](../../AHT/Common/Pairing/WalshRank.lean) · [Common.Pairing.LocalRank](../../AHT/Common/Pairing/LocalRank.lean) · [Common.Pairing.Constant](../../AHT/Common/Pairing/Constant.lean)

4. An orthogonal basis change preserves squared row norm p. Integration over support of measure |I|/k bounds dimension by p|I|/k. [Common.Pairing.WalshRank](../../AHT/Common/Pairing/WalshRank.lean)

### Walsh directions and rank

1. Expand over each parent interior in child coordinates. Descending mixed derivatives isolate coefficients by total degree. Walsh orthogonality identifies the kernel and centering removes constants. [Common.Pairing.MixedPartials](../../AHT/Common/Pairing/MixedPartials.lean) · [Common.Pairing.TensorTable](../../AHT/Common/Pairing/TensorTable.lean) · [Common.Pairing.Diagonal](../../AHT/Common/Pairing/Diagonal.lean) · [Common.Pairing.Descending](../../AHT/Common/Pairing/Descending.lean) · [Common.Pairing.WalshRank](../../AHT/Common/Pairing/WalshRank.lean)

2. The top mixed derivative recovers every Walsh column on the test side. The orthogonal complement of the row space is supported off I, giving row dimension at least m_test |I|/k. [Common.Pairing.Constant](../../AHT/Common/Pairing/Constant.lean) · [Common.Pairing.TensorGrid](../../AHT/Common/Pairing/TensorGrid.lean) · [Common.Pairing.TensorTable](../../AHT/Common/Pairing/TensorTable.lean)

3. Maximize the sum of the image dimensions over all subsets. A nonzero kernel vector and the constant give dimension at least two on E_I. The factor of two forces a test direction outside the image. [Common.Pairing.RankSum](../../AHT/Common/Pairing/RankSum.lean) · [Common.Pairing.Coefficients](../../AHT/Common/Pairing/Coefficients.lean)

4. A rank-one variation adds the span of the chosen direction to the image of E_I for any nonzero parameter. For each subset a rank-sized minor remains nonzero near zero by continuity of the determinant. This contradicts maximality. [Common.Pairing.RankSum](../../AHT/Common/Pairing/RankSum.lean)

5. The Gram polynomial is nonzero, of degree at most 2m_loc. Continuity of the integrals, compactness and finitely many spaces bound the coefficient norm away from zero. *[Common.Pairing.Determinant](../../AHT/Common/Pairing/Determinant.lean) · [Common.Pairing.Monomials](../../AHT/Common/Pairing/Monomials.lean) · [Common.Pairing.MatrixSelection](../../AHT/Common/Pairing/MatrixSelection.lean)*

### Independent permutations

1. Normalized volume gives L⁻¹. Given the first permutation, subtree moments add affinely and centered cross terms vanish. [Common.Pairing.Moments](../../AHT/Common/Pairing/Moments.lean) · [Common.Pairing.Expansion](../../AHT/Common/Pairing/Expansion.lean)

2. Order by total degree to obtain a triangular matrix with positive diagonal. The designated subtree acts by an invertible affine map. [Common.Pairing.Triangular](../../AHT/Common/Pairing/Triangular.lean) · [Common.Pairing.CrossMoment](../../AHT/Common/Pairing/CrossMoment.lean)

3. Along a fixed address distinct nodes give independent uniform outputs. Fubini and centering give E[Z]=0. Integrate the subtree product law conditional on the root and swap two partners to obtain an outer product. [Common.Pairing.RandomRoute](../../AHT/Common/Pairing/RandomRoute.lean) · [Common.Pairing.CrossMoment](../../AHT/Common/Pairing/CrossMoment.lean) · [Common.Pairing.RootMean](../../AHT/Common/Pairing/RootMean.lean) · [Common.Pairing.Offsets](../../AHT/Common/Pairing/Offsets.lean)

4. Equal-cell averages preserve leading terms. Axis counts above the degrees force polynomial uniqueness. Centering and partner swaps generate outer products spanning all matrices. [Common.Pairing.CellMeans](../../AHT/Common/Pairing/CellMeans.lean) · [Common.Pairing.TensorGrid](../../AHT/Common/Pairing/TensorGrid.lean) · [Common.Pairing.Span](../../AHT/Common/Pairing/Span.lean)

5. Choose a nonzero annihilating polynomial of minimal degree. Differencing in the second subtree cancels the top degree in the first. Invertibility extends translation invariance from integers to reals coordinatewise. *[Common.Pairing.Density](../../AHT/Common/Pairing/Density.lean) · [Common.Pairing.Polynomial](../../AHT/Common/Pairing/Polynomial.lean) · [Common.Pairing.Moments](../../AHT/Common/Pairing/Moments.lean)*

### The joint recursion

1. Q₀ uses independent uniform permutations. Condition Qⱼ₊₁ on all local gains ≥ε. Contractions give Gram eigenvalues in [0,1], so the determinant is ≤ every unit Rayleigh quotient. Failure implies determinant &lt;ε² before normalization. [Common.Pairing.JointCondition](../../AHT/Common/Pairing/JointCondition.lean) · [Common.Pairing.OrthoLocal](../../AHT/Common/Pairing/OrthoLocal.lean) · [Common.Pairing.UniformLocal](../../AHT/Common/Pairing/UniformLocal.lean) · [Common.Pairing.GramThreshold](../../AHT/Common/Pairing/GramThreshold.lean) · [Common.Pairing.MatrixSelection](../../AHT/Common/Pairing/MatrixSelection.lean)

2. Use the same law Q_i for all independent trees with i≤j. Compactness of the unit sphere of matrix monomial coefficients supplies common h and δ before choosing p, ε and j. [Common.Pairing.JointPoly](../../AHT/Common/Pairing/JointPoly.lean) · [Common.Pairing.JointRecursion](../../AHT/Common/Pairing/JointRecursion.lean)

3. Expand h levels and drop at most N_h conditioning factors at cost (1−p)^(−N_h). Each joint prefix has mass (L!)^(−N_h). Q₀ retains independent permutations. [Common.Pairing.JointLaw](../../AHT/Common/Pairing/JointLaw.lean) · [Common.Pairing.JointCondition](../../AHT/Common/Pairing/JointCondition.lean) · [Common.Pairing.JointRecursion](../../AHT/Common/Pairing/JointRecursion.lean)

4. Keep one deep subtree per tree. The common law is Q_max(i−h,0). Compactness bounds transformed coefficient norms below by η. Prefix integration gives qⱼ(t)≤γqⱼ(t/η). [Common.Pairing.JointPoly](../../AHT/Common/Pairing/JointPoly.lean) · [Common.Pairing.JointRecursion](../../AHT/Common/Pairing/JointRecursion.lean)

5. Choose p so γ&lt;1. Iterate m times below δη^m and use qⱼ≤1 to obtain γ^m uniformly in j. [Common.Pairing.JointRecursion](../../AHT/Common/Pairing/JointRecursion.lean)

### From local bounds to global bounds

1. Drop conditioning at levels 1 through s with exponent ∑ L^i. The k remaining subtrees have independent laws Q_max(j−s,0). Choose m before ε. A finite union bound closes induction including j=0. [Common.Pairing.JointFrontier](../../AHT/Common/Pairing/JointFrontier.lean) · [Common.Pairing.JointSelection](../../AHT/Common/Pairing/JointSelection.lean)

2. Qⱼ gives almost sure feasibility above depth j. Nested nonempty closed feasible sets yield one tree and a common positive bound for all nodes, matrices and vectors. [Common.Pairing.JointFrontier](../../AHT/Common/Pairing/JointFrontier.lean) · [Common.Pairing.MatrixSelection](../../AHT/Common/Pairing/MatrixSelection.lean)

3. Use UR_c on the origin block and U on R_cf elsewhere. Equal volumes L^(−ℓ) and zero extension give orthogonality. On the remaining rings R_c has lower bound c. [Common.Pairing.LocalProjection](../../AHT/Common/Pairing/LocalProjection.lean) · [Common.Walsh.Transport](../../AHT/Common/Walsh/Transport.lean)

4. On ordinary blocks apply U\* to UR_cU\* v. Measure-preserving conjugation preserves ring averaging, giving β=cε in both directions. [Common.Pairing.LocalProjection](../../AHT/Common/Pairing/LocalProjection.lean) · [Common.Walsh.Transport](../../AHT/Common/Walsh/Transport.lean)

### Approximation and the common class

1. Bound a tensor spline on a common dyadic grid by scaling the polynomial estimate in each coordinate. Fubini and orthonormality give the coefficient bound and the envelope. [Common.Support.Envelope](../../AHT/Common/Support/Envelope.lean) · [Common.Support.Matrix](../../AHT/Common/Support/Matrix.lean)

2. Change variables in the Fourier integral on the affine regions. The Jacobian and frequency scaling are fixed, so the transformed Sobolev norm has the same order. [Common.Support.AffineEnergy](../../AHT/Common/Support/AffineEnergy.lean) · [Common.Support.AffineSeries](../../AHT/Common/Support/AffineSeries.lean) · [Examples.Box.Pull](../../AHT/Examples/Box/Pull.lean)

3. Take s=min(p_w,κ_w+1). At low degree use interpolation and Young to trade half the main term for K^(−p_w/d_w). Enlarge constants for small K and transport projections isometrically. [Common.Approximation.Cube](../../AHT/Common/Approximation/Cube.lean) · [Common.Approximation.Hilbert](../../AHT/Common/Approximation/Hilbert.lean) · [Common.Approximation.Extension](../../AHT/Common/Approximation/Extension.lean) · [Common.Approximation.Interpolation](../../AHT/Common/Approximation/Interpolation.lean) · [Common.Support.Projection](../../AHT/Common/Support/Projection.lean)

4. Use posterior weights given X,W for the density bound. Under the null choose one solution, apply conditional Jensen to control distance by the density bound times structural L² error, then take infima. [Common.Posterior](../../AHT/Common/Posterior.lean) · [Common.Support.Restricted](../../AHT/Common/Support/Restricted.lean) · [Common.Support.FullClass](../../AHT/Common/Support/FullClass.lean)

5. Replace each observation independently of θ. Bound risk on the hard subfamily before enlarging it. Scale the constant once by ωλ. The fixed-marginal result retains uniform marginals. *[Common.Transfer](../../AHT/Common/Transfer.lean) · [Common.Support.Cases](../../AHT/Common/Support/Cases.lean) · [Common.Support.FullClass](../../AHT/Common/Support/FullClass.lean)*

## Proposition C.1

The [regularized test](../../AHT/Statements.lean#L181-L198) uses the same rejection rule. For size, the proof bounds the penalty of a null comparator. For power, the selected fit need only be feasible.

### The criterion and optimization error

1. For each candidate K&lt;n hold the observed frame and instruments fixed while minimizing the squared norm of the average weighted score. [Raw.Approximate](../../AHT/Raw/Approximate.lean) · [Main.Rule](../../AHT/Main/Rule.lean)

2. Integrate squared error over the support using counting and Lebesgue measures. Take the infimum over affine functions and divide by the volume of the support. The zero function gives a finite upper bound. [Raw.MixedVolume](../../AHT/Raw/MixedVolume.lean) · [Raw.MixedPenalty](../../AHT/Raw/MixedPenalty.lean) · [Raw.AffinePenalty](../../AHT/Raw/AffinePenalty.lean)

3. When the sample variance of Y is zero, [`mixedPenalty_zero`](../../AHT/Raw/MixedPenalty.lean#L93) gives Pₙ(φ)=0. The penalty enters the statistic only through the restricted fit. [Raw.MixedPenalty](../../AHT/Raw/MixedPenalty.lean) · [Main.Rule](../../AHT/Main/Rule.lean)

4. **Scope.** For fixed d_x, the choice λ_n = 9√d_x/n satisfies the rate condition. The fit must be feasible and measurable and meet the objective bound. A stopping rule alone does not imply that bound. The result here concerns the quantile model. [Raw.MixedPenalty](../../AHT/Raw/MixedPenalty.lean)

5. The penalty weight is nonnegative and of order 1/n. A single constant C > 0 gives the tolerance C/n for every positive sample size, sample, selected pair and competitor. Measurability of the selected values gives a measurable rejection event. *[Raw.MixedPenalty](../../AHT/Raw/MixedPenalty.lean) · [Raw.Approximate](../../AHT/Raw/Approximate.lean) · [Main.Approximate](../../AHT/Main/Approximate.lean)*

### Uniform control of the penalty

1. Finite bounded brackets give a common envelope on H₀. Bound variance by the empirical second moment and use the zero affine function to bound the normalized integral by the squared envelope. [Computation.Penalty](../../AHT/Computation/Penalty.lean)

2. Use disjoint pairs, discarding the last observation for odd n. The centered sum of squares yields the denominator bound with factor 1/(2n). [Computation.Variance](../../AHT/Computation/Variance.lean)

3. The marginal inherits the density bound. At t=1/(4f̄) each distant pair has probability ≥1/2 and variance ≤1/4. Independence and Chebyshev bound failure by 4/⌊n/2⌋ uniformly in the law. [Computation.Separated](../../AHT/Computation/Separated.lean) · [Computation.Count](../../AHT/Computation/Count.lean)

4. For n≥2 use ⌊n/2⌋≥n/3 to get variance ≥t²/24 on one event for all candidates and dimensions. [Computation.Variance](../../AHT/Computation/Variance.lean) · [Computation.RegularizedSize](../../AHT/Computation/RegularizedSize.lean)

### Size and power under regularization

1. On the upper grid use h_n off the scan for size only. On the scan compare the fit with h_n and discard its nonnegative penalty. If λ_n≤A/n and P_n≤M then C₁=AM+C works on both sets. [Main.Approximate](../../AHT/Main/Approximate.lean) · [Computation.RegularizedSize](../../AHT/Computation/RegularizedSize.lean) · [Size.Comparator](../../AHT/Size/Comparator.lean)

2. Multiply by n and divide the slack C₁ by τ(1−τ)√J. The diagonal correction subtracts the fitted squared score from the comparator's. *[Size.Restricted](../../AHT/Size/Restricted.lean) · [Size.Size](../../AHT/Size/Size.lean)*

3. The smallest J has order √log n. The worst remainder O((log n)^(−1/4)) is o((log log n)^(−3/4)) uniformly over the scan. *[Size.Size](../../AHT/Size/Size.lean) · [Size.Comparison](../../AHT/Size/Comparison.lean)*

4. Taking roots adds √C₁/√n. Use the empirical bounds at the comparator and fit to obtain the projected rate n^(−3/7)+√(J/n) before applying the sieve bridge. [Size.Fit](../../AHT/Size/Fit.lean) · [Size.Restricted](../../AHT/Size/Restricted.lean)

5. Apply the bridge bound across the upper grid, adding J^(−w). Substitute the population diagonal. The empirical bound covers the entire restricted sieve. [Size.Restricted](../../AHT/Size/Restricted.lean) · [Size.Comparison](../../AHT/Size/Comparison.lean)

6. One h_n works for all dimensions. Bound the maximum positive part uniformly in the fixed null law and its solution before passing to the random grid. *[Size.PrimitiveSize](../../AHT/Size/PrimitiveSize.lean) · [Main.Size](../../AHT/Main/Size.lean)*

7. Intersect the selected-pair event with the simultaneous lower bound for every feasible fit. The regularized fit is defined there. Both events have probability tending to one uniformly over the specified alternatives. [Main.Power](../../AHT/Main/Power.lean) · [Power.FeasibleLower](../../AHT/Power/FeasibleLower.lean)
