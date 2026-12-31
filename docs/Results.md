# Results by paper number

[Main results](#main-results) · [Appendix A](#appendix-a) · [Appendix B](#appendix-b) · [Appendix C](#appendix-c)

Each number links to the statement in the [paper](https://arxiv.org/abs/2612.48573). Page links follow the first arXiv version. The guides explain the arguments, and the last column opens the proofs in Lean. See [Assumptions](Assumptions.md) for parameter ranges and uniformity conditions.

## Main results

The [paper statements](../AHT/Statements.lean) give the results in the `AHT` namespace. The table links to the underlying proofs.

- Theorem 3.1 covers [finite](../AHT/Statements.lean#L39-L43) and [infinite](../AHT/Statements.lean#L46-L49) smoothness.
- Theorem 3.2 applies to [any admissible test](../AHT/Statements.lean#L100-L108) and also gives [existence](../AHT/Statements.lean#L111-L120).
- Proposition A.1 covers [general supports](../AHT/Statements.lean#L152-L157) and [rectangles](../AHT/Statements.lean#L160-L166).
- Proposition C.1 gives the same probability bounds under [approximate minimization](../AHT/Statements.lean#L181-L198).

| Result | Conclusion | Lean proof |
| --- | --- | --- |
| [Theorem 3.1](https://arxiv.org/pdf/2612.48573v1#page=18) · [Guide](LowerBound.md#quantifiers-and-model) | Minimax lower bounds on the sum of the two worst-case errors | [Finite smoothness](../AHT/Common/Support/FixedMarginals.lean#L137-L141) · [Infinite smoothness](../AHT/Common/Support/FixedMarginals.lean#L143-L145) |
| [Theorem 3.2](https://arxiv.org/pdf/2612.48573v1#page=22) · [Guide](AppendixB/Review.md#size-and-power-in-theorem-32) | Uniform size control and power tending to one, with the same separation multiplier for power and risk | [Adaptive test](../AHT/Raw/Universal.lean#L72-L84) |
| [Proposition A.1](https://arxiv.org/pdf/2612.48573v1#page=93) · [Guide](AppendixAC/Review.md#proposition-a1) | A common class of laws for the lower and upper bounds | [General supports](../AHT/Common/Minimax.lean#L36-L45) · [Rectangles](../AHT/Common/Minimax.lean#L47-L57) |
| [Proposition C.1](https://arxiv.org/pdf/2612.48573v1#page=156) · [Guide](AppendixAC/Review.md#proposition-c1) | The guarantees of Theorem 3.2 extend to a regularized restricted fit with a uniform optimization error of at most C/n | [Mixed measure](../AHT/Raw/MixedPenalty.lean#L123-L157) · [Weight 9√dₓ/n](../AHT/Raw/MixedPenalty.lean#L160-L178) |

## Appendix A

The first two lemmas construct priors. The next three bound the risk of randomized tests at a suitable positive multiple of each [separation rate](../AHT/Main/Lower.lean#L11-L17).

| Lemma | Conclusion | Lean proof |
| --- | --- | --- |
| [A.1](https://arxiv.org/pdf/2612.48573v1#page=61) · [Guide](LowerBound.md#matching-measures) | Two priors match moments through order L, with one placing more than half its mass on a negative atom | [One-sided priors](../AHT/LowerBound/Priors.lean#L163-L189) |
| [A.2](https://arxiv.org/pdf/2612.48573v1#page=62) · [Guide](LowerBound.md#external-theorem) | For sufficiently large even L, symmetric priors match moments through order L while their first absolute moments differ by order 1/L | [Symmetric priors](../AHT/LowerBound/SymmetricPriors.lean#L119-L143) |
| [A.3](https://arxiv.org/pdf/2612.48573v1#page=63) · [Guide](LowerBound.md#boundary-rate) | The minimax risk tends to one at the boundary rate | [Boundary bound](../AHT/LowerBound/Three.lean#L23-L26) |
| [A.4](https://arxiv.org/pdf/2612.48573v1#page=63) · [Guide](LowerBound.md#dense-lower-bound) | For each α < 1, the multiplier at the dense rate can be chosen so that the lower limit of the minimax risk exceeds α | [Dense bound](../AHT/LowerBound/FourierMinimax.lean#L57-L63) |
| [A.5](https://arxiv.org/pdf/2612.48573v1#page=63) · [Guide](LowerBound.md#threshold-lower-bound) | The minimax risk tends to one at the threshold rate | [Threshold bound](../AHT/LowerBound/Three.lean#L28-L31) |

**Theorem 3.1.** The two versions of Theorem 3.1 in the first table allow additional restrictions on the marginals, provided both uniform laws satisfy them. The finite case [combines all three bounds](../AHT/Common/Support/FixedMarginals.lean#L98-L135) in that model. The infinite case uses the [dense bound alone](../AHT/Common/Support/FixedMarginals.lean#L73-L96). The versions without additional marginal restrictions cover [finite](../AHT/LowerBound/FourierMinimax.lean#L81-L85) and [infinite](../AHT/LowerBound/FourierMinimax.lean#L76-L79) smoothness.

**Proposition A.1.** The general and rectangular constructions allow the inverse smoothness index η and the entropy exponent q to vary separately. Setting η = q gives the special cases for [general supports](../AHT/Common/Minimax.lean#L77-L82) and [rectangles](../AHT/Common/Minimax.lean#L84-L90).

## Appendix B

The proof of Theorem 3.2 uses some results through their component bounds. In the tables below, **bold links** mark declarations used directly or indirectly in the [proof of Theorem 3.2](../AHT/Raw/Universal.lean#L70-L84). For B.1, B.2, B.6, B.9 and B.13, see the [individual bounds used in the proof](AppendixB/Review.md#dependencies-of-the-main-theorem).

### Grid selection and approximation

| Lemma | Conclusion | Lean proof |
| --- | --- | --- |
| [B.1](https://arxiv.org/pdf/2612.48573v1#page=111) · [Guide](AppendixB/Review.md#b1-crossing-and-endpoint) | The deterministic crossing index grows like log n and the endpoint error vanishes uniformly | [Crossing and endpoint](../AHT/RES/Endpoint.lean#L100-L116) |
| [B.2](https://arxiv.org/pdf/2612.48573v1#page=111) · [Guide](AppendixB/Review.md#b2-fixed-buffer) | One fixed buffer works for all laws and the ratio of the two grid indices tends to one | [Buffer](../AHT/RES/Buffer.lean#L89-L95) |
| [B.3](https://arxiv.org/pdf/2612.48573v1#page=112) · [Guide](AppendixB/Review.md#b3-row-spaces) | A matrix perturbation bound controls the distance between row spaces | **[Projectors](../AHT/UpperBound/RowSpace.lean#L84-L90)** |
| [B.4](https://arxiv.org/pdf/2612.48573v1#page=113) · [Guide](AppendixB/Review.md#b4-matrices-and-localization) | Matrix concentration, grid localization and orthogonal alignment hold on a common event of uniformly high probability | **[Joint event](../AHT/RES/MatrixEvent.lean#L37-L43)** |
| [B.5](https://arxiv.org/pdf/2612.48573v1#page=118) · [Guide](AppendixB/Review.md#b5-projection-bound) | The projected signal inherits a lower bound from the smaller instrument space | **[Projection](../AHT/UpperBound/Bridge.lean#L39-L56)** |
| [B.6](https://arxiv.org/pdf/2612.48573v1#page=119) · [Guide](AppendixB/Review.md#b6-strips-and-conditional-moments) | The density bound controls weighted strips and changes in conditional moments | [Full result](../AHT/UpperBound/MarginalOverlap.lean#L33-L44) · [Strip bounds](../AHT/UpperBound/Threshold.lean#L37-L47) |
| [B.7](https://arxiv.org/pdf/2612.48573v1#page=119) · [Guide](AppendixB/Review.md#b7-weighted-thresholds) | Weighted threshold deviations admit scalar and vector tail bounds over the sieve | **[Both bounds](../AHT/UpperBound/WeightedThreshold.lean#L51-L96)** |

### Size

| Lemma | Conclusion | Lean proof |
| --- | --- | --- |
| [B.8](https://arxiv.org/pdf/2612.48573v1#page=122) · [Guide](AppendixB/Review.md#b8-quantiles) | The adjusted chi-square critical values are bounded by 8√(log log n) after centering and scaling | [Scan](../AHT/Size/Reference.lean#L65-L80) · **[Grid bound](../AHT/Size/Grid.lean#L102-L110)** |
| [B.9](https://arxiv.org/pdf/2612.48573v1#page=122) · [Guide](AppendixB/Review.md#b9-anti-concentration) | The total probability in shrinking bands around the critical values vanishes | [Scan](../AHT/Size/Reference.lean#L151-L162) · [Grid bound](../AHT/Size/Grid.lean#L165-L178) |
| [B.10](https://arxiv.org/pdf/2612.48573v1#page=124) · [Guide](AppendixB/Review.md#b10-transfer-for-a-fixed-candidate) | For a fixed candidate with small coefficients, the feasible and oracle statistics are close across dimensions | [Fixed candidate](../AHT/Size/StandaloneTransfer.lean#L84-L100) · **[Transfer bound](../AHT/Size/Transfer.lean#L187-L198)** |
| [B.11](https://arxiv.org/pdf/2612.48573v1#page=124) · [Guide](AppendixB/Review.md#b11-restricted-fit) | A one-sided comparison controls the restricted fit using an auxiliary array with the oracle marginals | [Restricted fit](../AHT/Size/StandaloneFit.lean#L59-L70) · **[Comparison](../AHT/Size/Comparison.lean#L228-L247)** |
| [B.12](https://arxiv.org/pdf/2612.48573v1#page=124) · [Guide](AppendixB/Review.md#b12-marginal-approximation) | The sum of marginal approximation errors over each law’s grid vanishes uniformly | [Uniform limit](../AHT/Size/StandaloneSupremum.lean#L26-L47) · **[Normal comparison](../AHT/Size/DeJong.lean#L123-L135)** · **[Summation](../AHT/Size/Marginal.lean#L142-L162)** |

For B.12, the chi-square comparison uses the **[sum of independent variables](../AHT/Size/ChiSum.lean#L76-L97)**, the **[moments for one degree of freedom](../AHT/Size/ChiSum.lean#L99-L128)** and the **[Berry–Esseen bound](../AHT/External/ChiSquare.lean#L25-L34)**.

### Power

| Lemma | Conclusion | Lean proof |
| --- | --- | --- |
| [B.13](https://arxiv.org/pdf/2612.48573v1#page=134) · [Guide](AppendixB/Review.md#b13-dimension-for-power) | With uniformly high probability the grid contains a dimension with a lower bound on the signal and an upper bound on the critical value | [Selected pair](../AHT/Raw/Fluctuations.lean#L16-L23) · [Bounds](../AHT/UpperBound/SelectedPair.lean#L39-L55) |
| [B.14](https://arxiv.org/pdf/2612.48573v1#page=134) · [Guide](AppendixB/Review.md#b14-lower-bound-for-the-feasible-statistic) | Under separated alternatives the statistic admits a simultaneous lower bound over the restricted sieve | [Selected dimension](../AHT/Raw/Fluctuations.lean#L32-L34) · **[Lower bound](../AHT/Power/FeasibleLower.lean#L83-L97)** |
| [B.15](https://arxiv.org/pdf/2612.48573v1#page=137) · [Guide](AppendixB/Review.md#b15-linear-term) | The linear fluctuation is small relative to the squared signal | [Selected dimension](../AHT/Raw/Fluctuations.lean#L37-L53) · **[Uniform bound](../AHT/Power/AdaptiveLinear.lean#L85-L150)** |
| [B.16](https://arxiv.org/pdf/2612.48573v1#page=137) · [Guide](AppendixB/Review.md#b16-degenerate-quadratic-term) | The negative part of the degenerate quadratic term is negligible | [Selected dimension](../AHT/Raw/Fluctuations.lean#L57-L84) · **[One-sided bound](../AHT/Power/AdaptiveCanonical.lean#L103-L136)** |
| [B.17](https://arxiv.org/pdf/2612.48573v1#page=138) · [Guide](AppendixB/Review.md#b17-nested-brackets) | Adding the endpoints of nested brackets preserves the entropy order | **[Bracket construction](../AHT/Power/BracketEntropy.lean#L170-L196)** |

For B.16, the rough case also admits a **[two-sided bound](../AHT/Power/AdaptiveCanonical.lean#L43-L65)**. The [selected-dimension version](../AHT/Raw/Fluctuations.lean#L90-L123) controls the absolute value uniformly over all laws.

**Theorem 3.2.** The main proof allows any admissible choice of instrument directions. Lean also proves the [existence of an exact fit giving a measurable test](../AHT/Raw/Universal.lean#L46-L55). For the specific choice of directions constructed in the library, see the [existence result](../AHT/Raw/Theorems.lean#L44-L54) and the [result for a given fit at the selected dimensions](../AHT/Raw/Theorems.lean#L82-L95).

## Appendix C

For [Proposition C.1](AppendixAC/Review.md#proposition-c1), a single C works for every sample, selected dimension and feasible competitor. The mixed measure counts discrete tuples and integrates over continuous sections. The following variants explain how the proof treats other reference measures and exact minimizers.

| Setting | Lean proof |
| --- | --- |
| Approximate minimization | [General penalty](../AHT/Raw/Approximate.lean#L73-L81) · [Distance to affine functions](../AHT/Raw/Approximate.lean#L85-L113) · [Finite positive reference measure](../AHT/Raw/Approximate.lean#L177-L202) |
| Lebesgue measure on a bounded support with nonempty interior | [Measurable rejection](../AHT/Raw/Approximate.lean#L117-L132) · [Measurable fitted values](../AHT/Raw/Approximate.lean#L135-L152) · [Weight 9√dₓ/n](../AHT/Raw/Approximate.lean#L155-L172) |
| Exact minimization at positive sample variance | [Lebesgue measure](../AHT/Raw/AffinePenalty.lean#L163-L177) · [Any admissible directions](../AHT/Raw/Universal.lean#L58-L68) · [Selected dimensions with fixed direction rule](../AHT/Raw/Theorems.lean#L58-L68) · [All dimensions with fixed direction rule](../AHT/Raw/Theorems.lean#L71-L78) |
