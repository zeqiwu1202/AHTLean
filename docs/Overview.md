# How the proofs fit together

[Results by number](Results.md) · [Assumptions](Assumptions.md) · [Published inputs](Literature.md)

Theorem 3.1 asks how far an alternative must be from the null for any test to distinguish the two reliably. Theorem 3.2 asks which alternatives the adaptive test detects while controlling its size. The diagram groups the arguments that the four main results share. Each arrow can represent several steps in Lean.

```mermaid
flowchart LR
    E["Testing experiments"] --> L["Theorem 3.1"]
    E --> A["Proposition A.1"]
    G["Sieve construction"] --> A
    S["Size and power bounds"] --> T["Theorem 3.2"]
    F["Exact restricted fit"] --> T
    S --> C["Proposition C.1"]
    R["Regularized approximate fit"] --> C
```

## What limits the power of any test?

The [lower bound](../AHT/Main/Lower.lean#L26-L27) concerns the sum of the worst-case probabilities of a false rejection and a missed detection. The two worst cases may occur under different distributions. Fix any target below one. At a suitable positive multiple of the separation rate, the liminf of the minimax risk exceeds that target.

**[Theorem 3.1](../AHT/Common/Support/FixedMarginals.lean#L137-L145).** At finite smoothness, three experiments give the boundary, dense and threshold bounds in Lemmas A.3–A.5. The proof [takes the largest rate](../AHT/Main/Lower.lean#L75-L84) at each sample size. The same experiment need not dominate throughout. At infinite smoothness, the dense experiment suffices.

**[Proposition A.1](../AHT/Common/Minimax.lean#L36-L57).** Does the lower bound survive the extra restrictions used to analyze the adaptive test? The proof adapts the experiments and constructs sieve bases so that the lower bound holds on a [class of distributions](../AHT/Common/Support/FullClass.lean#L16-L31) satisfying the required geometry and approximation conditions. The [construction guide](AppendixAC/Review.md#proposition-a1) follows the ten steps.

## What does the adaptive test achieve?

The test scans a range of dimensions. It rejects if the statistic exceeds the critical value at any one of them.

- **[Size](Size.md).** Under the null, the proof places the random grid inside a deterministic grid with uniformly high probability. It [sums the tail bounds](../AHT/Size/Rejection.lean#L89-L111) over the latter grid and accounts for the probability that containment fails.
- **[Power](Power.md).** Under a separated alternative, it suffices to [find one dimension](../AHT/Main/Power.lean#L37-L71) that enters the grid and at which every feasible restricted fit yields a statistic above the critical value. The probability of this event tends to one uniformly.

**[Theorem 3.2](../AHT/Raw/Universal.lean#L70-L84)** uses exact minimization at the selected dimensions. Its [conclusion](../AHT/Main/ConditionalMoment.lean#L14-L21) gives asymptotic size at most α and power tending to one. The same separation multiplier gives a limiting upper bound of α on the sum of the two worst error probabilities.

**[Proposition C.1](../AHT/Raw/MixedPenalty.lean#L121-L157)** establishes the same bounds for a [regularized fit](AppendixAC/Review.md#proposition-c1). The penalty weight is nonnegative and of order at most 1/n. A single constant C bounds the optimization error by C/n across samples, selected dimensions and feasible competitors. The size proof accounts for this slack. The power proof needs only feasibility at the selected dimension.

The [dependency table](AppendixB/Review.md#dependencies-of-the-main-theorem) explains how Theorem 3.2 uses Lemmas B.1–B.17. Its Lean proof uses at least one of the indexed statements for each of twelve lemmas. For B.1, B.2, B.6, B.9 and B.13, it uses individual results proved along the way.
