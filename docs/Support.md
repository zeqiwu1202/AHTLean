# Proposition A.1, changes of support

`AHT.Common.Support` transports the cube construction to the structural and instrument supports.

## Step 1, complement maps

The namespace is `AHT.Common.Support`.

`Quantile` constructs the quantile function on the closed unit interval. Its distribution function proves exact measure transport. No atoms imply strict monotonicity since a constant segment would give positive mass to one point.
`Binary` rescales each real coordinate into the open unit interval with the sigmoid and interleaves the binary digits. A zero in every suffix makes the measurable encoding injective, including at dyadic inputs. `Iso` normalizes the two complement measures, proves that the encoded laws are atomless and explicitly uses the CDF as forward map and the quantile as inverse. Composition and rescaling restore the original masses. Zero mass is handled separately.
`Extend` glues two such maps along measurable patches. `Iso.extend` preserves the chosen maps exactly on the two patches. `Iso.pull` sets each basis function to zero on the measurable null exceptional set.

`Box.change` is an affine coordinate rescaling between two open rectangles. The Lebesgue law rescales by the inverse absolute determinant. `Box.interior_exists` constructs a centered interior cube of any prescribed mass strictly between zero and one.
`Chart.general` joins this rescaling to an isomorphism of the two complements. The maps transport normalized volume to the uniform distribution on the closed unit cube and back. The open and closed boxes induce the same restricted measures. `Chart.rectangle` gives a single affine map on an open rectangular support.
`Windows.instruments` (declaration `instruments`) puts a fixed instrument window with both local and auxiliary cubes inside the affine patch and gives the support map. `structural` takes the flattened coordinates of `LowerBound.StructuralDomain` and any contained rectangle of smaller volume. Neither construction uses a dyadic resolution, ill-posedness index or sample size.

## Step 10. Approximation on the support

`AffineEnergy` changes variables in the Fourier integral under the diagonal affine map. The Jacobian and the transformed frequency weight contribute fixed factors. `AffineSeries` applies this estimate to the full H^p norm, including fractional orders.

`CubeSpace` pulls the Fourier restriction space on the unit cube back by the instrument map. The two inverse identities show that a compact bump in the chosen rectangle agrees almost surely with the affine substitute on the entire domain. The constant term is represented by a smooth cutoff.
`Profiles` gives one fixed upper bound controlling the constant, auxiliary, and two local profiles at all resolutions, with the precise factors J^w and the respective coefficient norms. The estimate for the odd part includes the original volume normalization.
`Frame.control` and `Frame.cubeControl` construct the two sets of Sobolev estimates for the same dyadic family and the same instrument map.

`Moments` applies these estimates to `Common.Generated`. `Frame.cubeBall` proves that every measurable version of the conditional moment composed with the inverse support map equals a bounded-norm cube representative, almost everywhere for uniform volume. The statement holds after both independent outcome replacement and the fresh observation mixture.
`Frame.dense` and `Frame.finite` in module `Common.Support.Lower` prove the testing lower bound and both moment bounds on the exact same family. They choose the envelope before the coupling, mixture weight, sample size and testing level. No uniform Sobolev bound is assumed. The finite case has the same external Cai–Low input as the original lower bound. The projection and sieve hypotheses are separate from these steps.

## Joint specialization from original structural hypotheses

`Narrow` selects a smaller rectangle of probability below one and splits it exactly into the two original coordinate blocks. `Coordinates.baseline` and `Coordinates.extend` restrict both hypotheses to this region. `Coordinates.exists_coordinates` places the two structural windows in this one smaller rectangle and fixes a single structural support map. `Coordinates.separation` shows that the resulting image avoids a fixed neighborhood of the origin.
`Coordinates.infinite` and `Coordinates.finite` in `Common.Support.Minimax` give `Frame.TwoBounds` directly from the concrete ball and the structural assumptions used for Theorem 3.1. `Frame.exists_frame` and `Coordinates.exists_coordinates` provide the two support changes. The output concerns every coupling with the given marginals. Further conditions on the coupling are needed for the singular-value, projection and spline conclusions of Proposition A.1.

## Steps 2 and 3. Local and global kernels

`Coupling` transfers any coupling of the two uniform cube laws to the supports with the exact prescribed marginals. `Operator` constructs the conditional expectation as the adjoint of an isometric embedding composed with the other embedding. Its norm is at most one, and its bilinear form is the joint expectation of the two factors.

`Outside` and `Original.kill` (declaration `kill`) prove the vanishing of the original conditional expectations for every centered structural function vanishing almost everywhere on the image of the structural rectangle. The proof integrates the actual joint density outside its cells. `Coordinates.dense_original` and `Coordinates.full_original` verify this property for every law used in both lower bounds with the same separated rectangle. `Blended.blended` (declaration `blended`) derives the exact convex combination of the two operators, retaining weight ω on the original law. The inputs for the new draw are its two uniform marginals and its bilinear integral identity.

## Sieve design and singular values

`Poly` obtains the degree-dependent pointwise bound on the unit interval by mapping the finite dimensional polynomial space to continuous representatives. `Cell` proves its rescaling to every cell, including both endpoints. `tensor_grid_point` applies the scaled bound on the same dyadic grid in every coordinate and integrates the sections by Fubini. Orthonormality gives the bound for every coefficient vector. Choosing the vector of point evaluations gives the envelope. `brs_representatives` supplies the required uniform envelope for the actual balanced spline order for each positive dimension and degree.

`Dictionary` evaluates the columns after both pullbacks and gives an everywhere bound on the squared Euclidean norm. `Matrix` derives identity population Gram matrices and the cross-matrix compression formula. The canonical positive roots are identities. `Prefix` shows that the separately whitened retained frame still lies in the span of the first r columns. `SpectralClass.scan`, `SpectralClass.system` and `SpectralClass.geometry` build the actual RES scan, raw dictionary and population geometry, including both singular-value inequalities. The scan uses K = 10J and r = max(1,⌊J/10⌋).

`family_singular` gives the required spectral class on precisely the transformed family under the large-block pairing bounds, the finite-rank patch, the separated contrasts and a cube law representing the proposed operator. Its choices of the mixture weights and lower constant precede the sample size, original law and exponent.

## Step 10. Transfer to the observed coordinates

`Approx.CubeApprox` states the fixed-cube approximation estimate with the actual restricted Fourier norm and the first n columns. `Projection.projected` transfers that estimate to the span of the original pulled-back columns for every positive n using the two marginal maps and the minimal distance property of orthogonal projection. `SpectralClass.conditions` assembles `Raw.Conditions` for the exact population geometry and the retained prefix. The retained fraction is at least 1/20. The entropy, sieve inclusion and score measurability belong to the stated hypotheses. The final endpoints use `Approximation.cubeApprox`, with the one-dimensional integer spline estimate and the simultaneous extension estimate as published analytic inputs.

`SieveFit.null_bound` proves the second approximation inequality on every null law from the assumed structural approximation error and the conditional density bound. The proof takes the infimum directly, so it does not require a minimizing restricted parameter. `SieveFit.comparator` passes the result to the size theorem on any nested sequence of these sieves.

## Assembly

`Rectangular` covers all supports between the open and the closed coordinate boxes. `rectangular_frame` and `rectangular_coordinates` give global affine formulas with no exceptional points on either side. The structural design is still confined to a smaller rectangle.

`Realization.blend` mixes the actual measures and proves both marginal equations and the bilinear integral identity. `Separated` delays the first level to miss the structural rectangle using the actual supports of the tensor contrasts. `spline_family` combines these facts with the finite-rank kernel correction. This step does not assume the corrected coupling or any finite-block invertibility.

`combine` in module `AHT.Common.Support.Combined` constructs `Verified`, the simultaneous conclusions for one class of laws, from the original dyadic lower bound, the two large-block pairings, a realization of the damped operator, and the cube approximation estimate. The same representatives work for every admissible v = a / dₓ. The data for the RES scan and the raw conditions are built from the spectral constants for that class. The testing bound holds for every α < 1.

`Coordinates.common_infinite` and `Coordinates.common_finite` in `Proposition.lean` are the specializations to the two primitive classes of Theorem 3.1. `Columns` requires the actual continuous tensor representatives, with `Columns.affine` identifying every evaluation on a rectangular support, including the boundary. `TransportPairing.toDesign` connects the real transition law in `Kernel.Strength` and proves its contraction by `Kernel.transport_norm`. The only input for this reduction is the pair of large-block projection bounds for a common transport, for every averaging constant in (0,1).

### Uniform large-block bounds, Step 9

The statement for a fixed branching number and fixed transport t uses
`e : ι ≃ (Fin k → Fin (2^u))`, `g : ι ≃ (Fin d → Fin (2^v))`, `hu : 1 < 2^u`, `hv : 1 < 2^v`, orders O and P, and constants c ∈ (0,1), b > 0. On every n ≥ J₀, supply ℓ and s with the following four sets

* U = BRS.free κ k (u*ℓ) (O.cutoff n)
* V = BRS.test θ d (v*ℓ) (P.cutoff (10*n) - 1)
* U' = BRS.test κ k (u*ℓ) (O.cutoff n - 1)
* V' = BRS.free θ d (v*ℓ) (P.cutoff (BRS.retained n))

The inputs are positivity of O.cutoff n and P.cutoff (10*n), `Walsh.Fits` for these four sets at depth u*s and v*s, and `∀ p : List ι, ∀ a ∈ ({1,c} : Set ℝ), Walsh.RegularLeft e hu g hv κ θ s (Tree.atPath t p) b a U V ∧ Walsh.RegularRight e hu g hv κ θ s (Tree.atPath t p) b a U' V'`. The conclusion is both large-block bounds for this t with β = c*b. No further assumptions on restriction or extension.

`Blocks` lives in `AHT.Common.Support.Blocks`. The theorem `Pairing.Walsh.choose_blocks` supplies these hypotheses at every sufficiently large n for a fixed secondary depth s. The primary depth ℓ may depend on n.

`Part` defines the normalized restriction of a cube L² element to a path. `Energy` decomposes the inner product and the squared norm along the paths. `Origin` proves that the ring average commutes with restriction on the origin path, and is constant on every other path. `Lift` identifies restriction of both the transport and its inverse with the induced maps on the paired subtrees.

`Localize.part_free` (declaration `part_free`) places each restricted upper-sieve function in the local free space. `part_test` extends each test column by zero into the global lower sieve. `part_projection` and `part_bound` then show that testing an arbitrary local linear combination gives a bound on the restriction of the global orthogonal projection. These steps use the actual spline restriction and extension in `Walsh`.

`OnCells` proves the two cases for each direction. Off the origin path, the added constant is still in the local free space. `CellTest` tests with the chosen columns on paired cells. `Assembly.paired_of_blocks` (declaration `paired_of_blocks`) sums the squared inequalities along the common permutation, cancels the normalization and proves both bounds with constant c b.

### Full class

`AllDimensions` gives both singular-value estimates and the prefix comparison for every positive dimension. `Enlarge` proves monotonicity of the risk and the binary minimax value. `FullClass` defines the ambient class by the original marginal and regularity requirements, Gram and envelope bounds, the two singular-value conditions, and the approximation inequalities. `Verified.full` transfers the testing lower bound to that class. Marginal uniformity and the mixture construction hold on the proving subfamily only.

`Cases.combine_cases` (declaration `combine_cases`) handles q = 0 and q > 0. The latter retains the external Cai–Low input. `Endpoints.general_support` and `Endpoints.rectangular_support` (declarations `general_support` and `rectangular_support`) give the conclusions for measurable and rectangular supports, conditional on `TransportPairing`. The tree proof supplies the paired inequalities via `paired_of_blocks`, leaving only the choice of branching and orders to the outer theorem. The geometric, structural, entropy, restricted sieve and smoothness assumptions remain explicit. The cube step uses `Sande` and `Rychkov`.
