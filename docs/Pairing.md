# Proposition A.1. Local rank and tree permutations

Steps 4–9 of Proposition A.1 use the local spline spaces, rank estimates and random permutation trees in `AHT.Common.Pairing`.

## Local matrices and Walsh bounds

For fixed permutations outside the chosen subtrees write the pencil as
\[
N(\Xi)=N_*+\sum_i A_i\Xi_i B_i,\qquad
E_I=\bigcap_{i\notin I}\ker B_i,\qquad
L_I=\sum_{i\in I}\operatorname{range}A_i .
\]
The maps $A_i$ incorporate $c_0 L^{-s-1}\Gamma_i'$ and $B_i$ represents $\Lambda_i$. For the reverse projection use the transposed moment matrices. The constant column belongs to every $E_I$ and has a fixed nonzero image.

The Walsh support bound follows from orthogonality and Parseval's identity. In decreasing order of total degree, `Eliminates.bound` applies rank-nullity to the nonconstant groups. The proof separates one scalar coordinate for the constant. Deleting its index in `LeadingTable.free` gives exactly $m_{\rm loc}-1$ nonconstant products. On the test side the top mixed derivative is injective. Applying the support bound to the orthogonal complement of the row space gives the second inequality. Thus `free_with_constant` and `all_test_rank` give
\[
k\dim E_I\le k+(m_{\rm loc}-1)|I|,\qquad
k\dim L_I\ge m_{\rm test}|I|.
\]

## Rank-one perturbation

In [RankSum](../AHT/Common/Pairing/RankSum.lean), `rank_sum_full_rank` chooses $\Xi$ maximizing $\sum_I\dim(N(\Xi)E_I)$. A nonzero kernel vector $u$ belongs to the space $E_I$ for its active set. The constant column gives a nonzero image there. Rank-nullity gives $\dim E_I\ge2$, and the two Walsh bounds and $m_{\rm test}\ge 2m_{\rm loc}$ give $\dim L_I\ge\dim E_I>\dim(N(\Xi)E_I)$.

Choose $i\in I$ and $w$ with $A_iw$ outside this image. The change $t w(B_iu)'$ in `rank_one_pencil` adds $t\langle B_iu,B_iz\rangle A_iw$ to $N(\Xi)z$. By `rank_one_image`, for $t\ne0$ the new image on $E_I$ is the old one plus the span of $A_iw$. For each image space `rank_persists` chooses preimages of a basis and extends its coordinate functionals. The associated square minor is the identity at zero. By continuity its determinant stays nonzero near zero. The finitely many subspaces admit one common nonzero parameter, contradicting maximality.

## A common threshold at every node

The main proof uses `Tree.Joint.select`. On the infinite tree of permutation labels, `iidTree` is the independent uniform product law. The lemma `iid_step` shows that joining an independent root and independent subtrees preserves this law. For the closed set $G$ imposing the local minimum stretch bounds, let $Q_0$ be the product law and $Q_{j+1}$ the law of an independent root joined to $L$ independent $Q_j$ subtrees, conditional on $G$.

In [Monomials](../AHT/Common/Pairing/Monomials.lean), `Poly.expression` expands each polynomial in the entries of the $k$ moment matrices, indexed by the subtree, row and column. The lemma `Monomials.coefficients` uses polynomial separation to identify its coefficients uniquely from evaluations on trees. It also proves that the squared norm of the vector equals the sum of the squared monomial coefficients through the prescribed total degree. [JointSelection](../AHT/Common/Pairing/JointSelection.lean) uses this map into Euclidean space.

In `JointRecursion`, the $k$ independent trees have the same law $Q_i$ with $0\le i\le j$. Take the supremum over this common index and joint polynomials of unit coefficient norm. With $N_h=k\sum_{r=0}^{h-1} L^r$, `expand_all` bounds the cost of removing conditioning at these positions. A specified prefix of the $k$ trees has probability $(L!)^{-N_h}$ and excludes the small-ball event. For other prefixes retain one subtree per tree. The joint invertible affine substitution has coefficient norm bounded below by $\eta$, yielding
\[
q_j(t)\le (1-p)^{-N_h}(1-(L!)^{-N_h})q_j(t/\eta).
\]
Choose $p$ so the factor $\gamma$ is less than one. For $0<t<\delta\eta^m$, `joint_iterate` applies this bound $m$ times to obtain $q_j(t)\le\gamma^m q_j(t/\eta^m)\le\gamma^m$. The argument in `JointFrontier` treats levels $1,\ldots,s$ below the root. The remaining subtrees have law $Q_{\max(j-s,0)}^{\otimes k}$. A finite union bound gives a common threshold and `viable` intersects nested compact sets to find one tree feasible at every node.

## From affine local matrices to a uniform singular value bound

`Tree.select_matrices` treats a family of local matrices with possibly different row and column counts. It gives one infinite tree and one $b>0$ such that $b\|x\|_2\le\|Nx\|_2$ for every path, matrix and Euclidean vector $x$. The inputs are affine recursion for tree moments, spanning by moment differences, matrix continuity, `OrthoChart` and `FullVariation`. The latter requires affine dependence on the designated subtree moment for fixed remaining subtrees and one injective value in the unrestricted matrix space, whether or not realized by a tree.

`Polynomial` and `Density` prove degree reduction by finite differences, restriction to lines, extension from integer to real periods and multivariate separation. `Moments` uses invertible affine actions of two distinct subtrees to show that a nonzero polynomial cannot vanish on the whole moment set. `PolySpace` uses powers of the space of affine functions to prove finite dimensionality at fixed degree. `Grafting` defines the simultaneous substitution of selected subtrees. The lemma `form_ne` uses multivariate separation to show that each resulting polynomial is nonzero. `Determinant` bounds the degree of the Gram determinant by twice the column count and equates nonvanishing with column independence. `OrthoLocal` chooses orthonormal bases in the actual column spaces. `UniformLocal` proves contraction of local compressions using the transport operator and its adjoint. `GramThreshold` places the eigenvalues of $N^\top N$ in $[0,1]$, so $\det(N^\top N)\le\|Nx\|^2/\|x\|^2$ for each nonzero $x$. On the failure event some such ratio is below $\epsilon^2$.

## Spanning by moment differences and projections in both directions

`Permutations.select_permutations` treats matrix moments of permutation trees. For a fixed input address, `RandomRoute` shows that successive levels visit distinct nodes and the output address has uniform product law. `CrossMoment.iid_moment` uses Fubini and centered monomials to prove $\mathbb E Z=0$. `RootMean` integrates over the subtree product law with a fixed root permutation and places differences of conditional means in the span of moment differences. `Offsets` exchanges two partners and uses differences of outer products to obtain the whole space. `Triangular` proves invertibility of the subtree affine maps.

`LocalProjection.pairs_of_local` constructs `AHT.Common.Geometry.Pairs`. Assume orthogonal energy decomposition into the origin block and other blocks, isometric and mutually orthogonal local test frames, and matrix entries given by the corresponding inner products. A local lower bound $b$ then gives the global bound $cb$. The forward operator is $UR_c$ and the reverse operator is $R_cU^*$, with $UAU^*$ in paired coordinates. Summing bounds for mixtures of projections over blocks controls the sum of squared tests by the population projection norm.

## Derivative groups and local variation

In the chosen subcell coordinates `parentCell` is the interior of the entire parent cell. `TensorTable.constant_on_parent` turns vanishing nonconstant coefficients into constancy on that cell. `MixedPartials` applies `iteratedDeriv` to each axis at the specified order, requiring agreement with the expansion only on the open set. `TensorTable.mixed_eval` evaluates derivatives at interior points. `LeadingTable.walsh_derivative` gives a nonzero common factor times a Walsh sum. `derivative_kernel` identifies the kernels on the remaining subspace and `descend` recursively restricts to derivative kernels. `free` and `test` use the same interior point. Constancy of the relevant derivatives within each cell makes the result independent of this choice.

## Subcell moments

`CellMeans` proves spanning for univariate subcell moments by differencing integrals. If a linear combination averages to zero on every subcell, its primitive vanishes at $q+1$ endpoints and has degree at most $\kappa+1<q+1$. `TensorMeans` extends the argument coordinatewise. Centered nonconstant monomials still span and have mean zero for $q>\kappa$. `Binomial` and `Expansion` expand translated and scaled powers, giving affine formulas, triangularity and diagonal entries strictly between zero and one.

`Streams` and `Route` construct the measure-preserving tree permutation and its inverse on independent uniform sequences of subcell addresses. `Coding` gives a continuous base-$q$ series for the coordinates. `Expectation` and `Centering` establish centered moments and bilinear integration formulas. In `CrossMoment`, `Grid.equation` proves the moment recursion for the integrals. Thus `Grid.select_grid` derives a uniform positive bound from the two grid labelings, degree restrictions, matrix continuity and `FullVariation`. The construction supplies spanning, recursion and polynomial separation.

## Pairing on Lebesgue unit cubes

In `CubeIso.lean`, `Grid.pairing e hq g hr t` returns `AHT.Common.Support.Iso (uniformCube d) (uniformCube d')`. The two grid labelings are $e:\iota\simeq(\mathrm{Fin}\ d\to\mathrm{Fin}\ q)$ and $g:\iota\simeq(\mathrm{Fin}\ d'\to\mathrm{Fin}\ r)$, with $q,r>1$ and $t:\mathrm{List}\ \iota\to\mathrm{Equiv.Perm}\ \iota$. Both $\iota$ and the permutation alphabet are discrete. The pairing and inverse are measurable, preserve Lebesgue measure on the cubes and compose to the identity almost everywhere in both orders.

`ChildCube` uses `Support.Box.transport` for the scaling factor and equal volumes of subcells. `Split` inverts the explicit floor and affine maps on open subcells and identifies the joint law of the first digit and remainder. `Decode` proves that decoded digits are independent uniform variables. A geometric error bound shows that encoding them recovers the point almost everywhere. `Grid.moment_integral` identifies `Grid.moment` with the monomial integral of the pairing map on the unit cube. `Grid.pairing_integral` gives change of variables for measurable products. In `CubeForms`, `continuous_localMatrix` proves continuity in the permutation labels for integral matrices with integrable structural functions and continuous instrument functions.

## One tree for a finite family of integral matrices

`Grid.uniform_forms` handles both directions for finite families on the unit cube. Structural functions are bounded measurable and instrument functions continuous. The column and row counts satisfy $2n\le m$. On the free side, `FreeOn` requires centered polynomial expansions on the selected subcells with a separate constant column and descending elimination of the Walsh groups. On the test side, `TestOn` requires a column with nonzero mean and an injective highest-order Walsh coefficient map. The reverse direction transposes the integral matrix. One tree and one $b>0$ bound the least singular value from below at every node for every matrix. Norms here are Euclidean norms of coefficients in the chosen bases.

From `Paths` through `FormExpansion`, replacing subtrees at the same level one at a time gives the affine identity `Grid.matrix_graft` with its volume factor. It holds for arbitrary polynomial expansions and permits piecewise constant terms on structural rings. `Constant` and `Coefficients` prove the full rank criterion with a constant column. `Directions` uses both marginals to identify the constant column and applies the criterion in both directions.

## Paths, rings and spline expansions

`Cells` and `FlatCell` identify the pairing along a path on the open cube with a rescaled subtree and identify depth-$s$ paths with coordinates on a grid of $2^{us}$ intervals per axis. `Tree.partner_picked` shows that selecting one subcell per structural cell permutes the instrument parent cells with one selected subcell in each. By `RingCells`, avoiding the origin in the last step places the whole subcell in a single ring. `Mixed` and `MixedForms` show that ring projection preserves constants and integrals, give bounded measurable representatives and verify `FreeOn` and `TestOn` for $cf+(1-c)Af$ whenever $c\ne0$.

`Diagonal`, `Descending` and `TensorTable` form groups from univariate expansion tables and verify descending elimination. `Binary` proves orthogonality of equal-order Walsh signs in binary coordinates. `Primitive` writes each repeated integral as a difference of two truncated powers per dyadic interval. `Truncated` expands these powers on the selected subcell. `TensorGrid` establishes `Walsh.system_free` and `Walsh.system_test`, using a test column with nonzero mean for the latter. The local columns are `Walsh.column κ L v` with $L=us$, `BRS.Index d` as the type of $v$ and univariate factors `Walsh.factor κ L (v a)`. Only integrals over the unit cube use these functions.

## Test column means and the local bounds

`FiniteDifferences` pairs terms by flipping a bit. The Walsh-weighted sum vanishes for powers of degree below the number of active bits and is strictly positive at equality. `Endpoints` applies this to differences at the endpoints of truncated powers to prove `primitive_left` and `primitive_right`. `Mean` integrates truncated powers against Lebesgue measure and proves strict positivity of the test mean for exactly $\kappa$ active bits on each axis. `Witness` selects an element of any nonempty `BRS.test` and deletes bits down to $\kappa$ on each axis. Deletion cannot increase total weight, so the required column exists.

`Walsh.uniform_local` applies the construction to `Kernel.transport` and the spaces `Walsh.space`. The inputs are equally sized grid label sets, positive dimensions and degrees, more subcells per axis than the degree, $0<c<1$, finite families of BRS free and test sets, a common depth $s$ representing every index and at least twice as many test columns as free columns on each side. One tree and one $b>0$ give both bounds below for every path, every local family and both mixing coefficients $1$ and $c$.

* In the forward direction, for every $x$ in the free column space there is a test function $y$ with $\|y\|\le\|x\|$ and $b\|x\|^2\le\langle UR_c x,y\rangle$.
* In the reverse direction, for every $y$ in the free column space there is a test function $x$ with $\|x\|\le\|y\|$ and $b\|y\|^2\le\langle UR_c x,y\rangle$.

All norms are $L^2$ norms on the unit cubes. Choose orthonormal bases in the local spaces and synthesize the projected coordinates into a test function. Contraction controls its norm. The modules in `AHT.Common.Walsh` and `AHT.Common.Support` choose thresholds across levels, restrict and extend global splines and sum the energies over subcells.
