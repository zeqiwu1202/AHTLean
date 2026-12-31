# Assumptions and quantifiers

Each assumption number opens the relevant page of the paper. The [proof index](proofs.json) lists the corresponding definitions in the `AHT` namespace. The [literature guide](Literature.md) gives the published results used as hypotheses.

## Sampling and the lower bound

**[Assumption 3.1](https://arxiv.org/pdf/2612.48573v1#page=17).** A law describes one observation. The sample has its n-fold product law. [Design.ConditionalDensity](../AHT/Core/Density.lean) specifies a jointly measurable conditional density of Y given (X,W), bounded by one constant across the family. The disintegration identity holds almost everywhere. A version on exceptional conditioning values can be chosen to integrate to one and obey the same positive bound.

**[Assumption 3.2](https://arxiv.org/pdf/2612.48573v1#page=17).** [StructuralDomain](../AHT/LowerBound/StructuralDomain.lean) and [Instruments](../AHT/LowerBound/FourierMinimax.lean) specify the supports. The structural class is a [Sobolev ball](../AHT/LowerBound/FourierBall.lean) with positive radius R and p_x > d_x/2. The conditional moments of all restricted functions belong to a common ball with p_w/d_w ≥ p_x/d_x. The [marginal formulation](AppendixAC/Review.md#assumptions-and-quantifiers) allows separate densities for X and W.

1. For finite p_R, [Local](../AHT/LowerBound/FourierPrimitives.lean) uses the reordered coordinates with 1 ≤ d_R ≤ d_x, p_R ≥ p_x and 0 ≤ r ≤ ⌊p_R⌋. The extension for each sufficiently small nonnegative perturbation agrees with the interior baseline on the separation region. At infinite smoothness the dense construction alone suffices.
2. [Primitives](../AHT/LowerBound/FourierPrimitives.lean) fixes the baseline strictly inside the ball and a smooth compactly supported direction of unit integral in absolute value. The same c_D and δ₀ work for every restricted function and every 0 < δ ≤ δ₀.

Theorem 3.1 takes the infimum over tests after fixing the class of laws. The two worst-case errors may come from different laws. The proof bounds randomized tests before restricting to binary tests. [Proposition A.1](AppendixAC/Review.md#proposition-a1) constructs a common class for the lower and upper bounds.

## Geometry and approximation

**[Assumption 3.3](https://arxiv.org/pdf/2612.48573v1#page=19).** [Scan](../AHT/RES/Scan.lean) uses the exponent a/d_x for the two singular value bounds. Its constants are fixed before the law and dimension. [Geometry](../AHT/Raw/Primitives.lean) gives the lower bound on the overlap with the retained frame. The dictionary construction gives r < J < K, while K ≤ D J and r ≥ b J compare the three dimensions uniformly.

**[Assumption 3.4](https://arxiv.org/pdf/2612.48573v1#page=19).** [The sieve bounds](../AHT/Raw/SieveBounds.lean) connect the following conditions to Theorem 3.2.

1. Positive definite population Grams define the whitened dictionaries. The two squared envelopes grow at most linearly in their respective dimensions. The proof controls the original sample matrices before using the singular-matrix convention.
2. Write w = p_w/d_w and q = d_R/p_R. Finite smoothness gives 0 < q ≤ 4/3. Infinite smoothness gives q = 0 and logarithmic entropy. The [Sobolev specialization](../AHT/Consequences/SobolevTest.lean) supplies bounded point evaluations. At each width up to one, occupied brackets have bounded endpoints and unused labels can repeat an occupied bracket. Pointwise measurability is required for the scores of each restricted sieve.
3. The projection inequality holds for every positive K, law and restricted function. The proof applies it at K = r(J) with w > 3/4 + a/d_x. The [null approximation](../AHT/Size/Comparator.lean) uses an infimum at each positive restricted dimension. A single deterministic comparator for each null law and n works across the grid by nesting.

[Theorem 3.2](AppendixB/Review.md) uses one observable test for every law and a common separation multiplier for power and risk. For size, work with a fixed null law and a zero-moment witness, then take uniform bounds. For power, use the selected pair and a lower bound simultaneous over all feasible fits. [Proposition C.1](AppendixAC/Review.md#proposition-c1) permits one positive tolerance constant C for all selected pairs, samples and n. The objective inequality is against every feasible competitor, including on samples of zero variance.

## How the assumptions enter the proofs

The same condition can play different roles in a lower and an upper bound. For example, in [Theorem 3.1](../AHT/Statements.lean#L39-L49) the density bound restricts the laws in the minimax problem. In [Theorem 3.2](../AHT/Statements.lean#L100-L108) the caller supplies it through [`Raw.Conditions`](../AHT/Raw/Test.lean#L14-L34).

| Result | Role of the assumptions |
| --- | --- |
| Theorem 3.1 | Assumption 3.1 defines the class of laws. Assumption 3.2 supplies the supports, ball and local primitives. Only the finite case requires the local perturbation. |
| Theorem 3.2 | Assumptions 3.1, 3.3 and 3.4 enter through the design, geometry, sieve bounds and null approximation. [The existence statement](../AHT/Statements.lean#L111-L120) constructs a test without taking a fitted rule as an input. |
| Proposition A.1 | The proof uses the lower-bound primitives, entropy, measurability and uniform approximation. It constructs the bases and verifies the additional conditions on the common class. |
| Proposition C.1 | The test uses the same assumptions as Theorem 3.2. The fit also satisfies [feasibility, measurability and a uniform objective bound](../AHT/Statements.lean#L181-L198). |

The [declaration index](proofs.json) assigns 22 definitions to the four assumptions. The [dependency check](../scripts/claims.py) compares their roles across 33 theorem statements, including the versions for [explicit sieve bounds](../AHT/Raw/SieveBounds.lean#L94-L114) and [direct instruments](../AHT/Guided/Direct/Guarantees.lean). It distinguishes references in parameter types, in definitions reached through those types, in the conclusion and in the remaining proof dependencies. For instance, a reference inside a proof cannot take the place of a required parameter.

The check also counts the parameters of the seven public statements and the constructors of fifteen structures, including implicit arguments. These checks track Lean declarations. Comparing each mathematical condition with the paper still requires reading the definitions.
