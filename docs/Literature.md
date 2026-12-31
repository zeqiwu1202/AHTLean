# Literature inputs

The proofs use eleven results from the literature as explicit hypotheses. Select an author’s name for the [publication details](#references) or a result label for the precise hypothesis in Lean.

## Lower bounds and approximation

| Reference | Hypothesis | Use in the proofs |
| --- | --- | --- |
| [Cai and Low (2011)](#t-tony-cai-and-mark-g-low-2011) · [Lemma 1 and Sections 3.1 and 7](../AHT/LowerBound/SymmetricPriors.lean#L33-L38) | Two symmetric laws match moments through an even degree. Their first absolute moments differ by twice the best uniform polynomial approximation error for the absolute value function. The scaled error has a positive limit. | Lemma A.2 constructs the priors for the threshold bound in Lemma A.5. [Theorem 3.1](../AHT/Common/Support/FixedMarginals.lean#L137-L145) uses this bound only for finite smoothness. |
| [Sande, Manni and Speleers (2020)](#espen-sande-carla-manni-and-hendrik-speleers-2020) · [Corollary 5 and Example 13](../AHT/Common/Approximation/Dyadic.lean#L18-L21) | On a dyadic mesh of width h, a tensor spline of degree κ ≥ 1 approximates a smooth function on the unit cube with L² error of order $h^{\kappa+1}$. | The [sieve approximation proof](Approximation.md#approximation-on-the-unit-cube) extends the estimate to fractional orders and to each sieve dimension in Proposition A.1. |
| [Rychkov (1999)](#vyacheslav-s-rychkov-1999) · [Universal extension](../AHT/Common/Approximation/Extension.lean#L24-L29) | One linear operator extends functions on the cube at all orders from 0 to p, with a bound at each order. | Proposition A.1 uses the same extension at 0 and p for interpolation. The [Hilbert space formulation](Approximation.md#classical-results-used-as-explicit-inputs) assumes the specialization to the dyadic Fourier norm. |
| [Nickl and Pötscher (2007)](#richard-nickl-and-benedikt-m-pötscher-2007) · [Corollary 2(2) and §3.3.2](../AHT/Examples/Cube.lean#L19-L22) | A Fourier ball on the cube has bracketing entropy exponent d/p for p > d/2. | The [restriction examples](Examples.md#entropy-of-fourier-balls) derive entropy bounds for additive, partially linear and single-index classes. |

[Proposition A.1](../AHT/Common/Minimax.lean#L26-L45) assumes the spline approximation and extension results. It requires the Cai and Low result only when the lower bound index η is positive.

## Size and power

[Theorem 3.2](../AHT/Raw/Universal.lean#L70-L84) and [Proposition C.1](../AHT/Raw/MixedPenalty.lean#L121-L157) take the same seven probability bounds as a single argument, [`Raw.Published`](../AHT/Raw/Theorems.lean#L17-L27). In Lemma B.7, q denotes the entropy exponent.

| Reference | Hypothesis | Use in the proofs |
| --- | --- | --- |
| [Tropp (2015)](#joel-a-tropp-2015) · [Theorem 6.1.1](../AHT/External/Tropp.lean#L13-L24) | Matrix Bernstein inequality for centered rectangular matrices with variance bounds in both directions. | [Lemma B.4](AppendixB/Review.md#b4-matrices-and-localization) controls sample Gram and cross-moment matrices over the grid. |
| [Bousquet (2002)](#olivier-bousquet-2002) · [Theorem 2.3](../AHT/External/Empirical.lean#L30-L37) | Upper tail bound for the absolute supremum of centered sums over a countable class with unit envelope. | [Lemma B.7](AppendixB/Review.md#b7-weighted-thresholds) combines concentration with an expectation bound for the weighted thresholds. |
| [Han (2021)](#qiyang-han-2021) · [Theorem 2.1(1)](../AHT/External/Empirical.lean#L78-L85) | Expected supremum bound for q > 1 at p = σ = 1, with entropy bounded by $\max(1,L\varepsilon^{-q})$. | Lean [recovers the entropy bound](../AHT/External/Empirical.lean#L51-L72) $L\varepsilon^{-q}$ at the scales used in Lemma B.7, where 0 < ε ≤ 1 and L ≥ 1. |
| [van der Vaart and Wellner (1996)](#aad-w-van-der-vaart-and-jon-a-wellner-1996) · [Lemma 2.14.3, p. 241](../AHT/External/Empirical.lean#L103-L115) | One-sided maximal inequality with L² brackets for a countable class. | Lean [applies the inequality to both signs](../AHT/External/Bracketing.lean#L25-L78) to obtain the bound used in Lemma B.7 for q ≤ 1. |
| [Döbler (2024)](#christian-döbler-2024) · [Corollary 2.2](../AHT/Size/DeJong.lean#L58-L66) | Normal approximation for a standardized degenerate quadratic statistic in terms of its fourth moment and sample size. | [Lemma B.12](AppendixB/Review.md#b12-marginal-approximation) controls the distance from the standardized statistic to the standard normal law. |
| [Berry (1941)](#andrew-c-berry-1941), [Esseen (1942)](#carl-gustav-esseen-1942) · [Classical i.i.d. inequality](../AHT/External/ChiSquare.lean#L17-L22) | For a fixed law with positive variance and finite third absolute moment, the bound is uniform in the threshold and sample size. | Lean [compares the standardized chi-square law to the same normal law](../AHT/External/ChiSquare.lean#L24-L34) in Lemma B.12. |
| [Giné and Nickl (2016)](#evarist-giné-and-richard-nickl-2016) · [Theorem 3.4.8, equation (3.159)](../AHT/External/Canonical.lean#L22-L27) | One-sided tail bound for a canonical U-statistic summed over unordered pairs. | Lean [applies the bound to both signs and rescales the sum](../AHT/External/Canonical.lean#L66-L89) for the ordered pairs in Lemma B.16. |

Berry and Esseen are cited for a single inequality. Two further references give context for the proofs. [Laurent and Massart (2000)](#b-laurent-and-p-massart-2000) give the chi-square bounds [derived in Lean](../AHT/Size/StandaloneChernoff.lean#L40-L63). [Shi and Yao (2024)](#ziming-shi-and-liding-yao-2024) discuss the extension operator.

## Reading the dependency index

For each theorem in the [proof index](proofs.json), `literature_inputs` lists the results supplied as parameters, including fields of structures such as `Raw.Published`. The field `indirect_literature_references` records other references to the literature in the dependency graph.

For example, [Lemmas A.3 and A.5](../AHT/LowerBound/Three.lean#L23-L31) use different parts of the same construction. The boundary bound in A.3 needs no Cai and Low hypothesis. The threshold bound in A.5 takes it explicitly. In Lean, `#check` displays theorem parameters and `#print axioms` reports logical axioms. See [Inspect a theorem](Modules.md#inspect-a-theorem).

## References

### Andrew C. Berry (1941)

The accuracy of the Gaussian approximation to the sum of independent variates. *Transactions of the American Mathematical Society*, 49(1), 122–136. DOI `10.1090/S0002-9947-1941-0003498-3`.

### Olivier Bousquet (2002)

A Bennett concentration inequality and its application to suprema of empirical processes. *Comptes Rendus. Mathématique*, 334(6), 495–500. DOI `10.1016/S1631-073X(02)02292-6`.

### T. Tony Cai and Mark G. Low (2011)

Testing composite hypotheses, Hermite polynomials and optimal estimation of a nonsmooth functional. *The Annals of Statistics*, 39(2), 1012–1041. DOI `10.1214/10-AOS849`.

### Christian Döbler (2024)

The Berry–Esseen bound in de Jong’s CLT. *Statistics & Probability Letters*, 215, article 110244. DOI `10.1016/j.spl.2024.110244`.

### Carl-Gustav Esseen (1942)

On the Liapounoff limit of error in the theory of probability. *Arkiv för Matematik, Astronomi och Fysik*, 28A(9), 1–19.

### Evarist Giné and Richard Nickl (2016)

*Mathematical Foundations of Infinite-Dimensional Statistical Models*. Cambridge University Press. DOI `10.1017/CBO9781107337862`.

### Qiyang Han (2021)

Set structured global empirical risk minimizers are rate optimal in general dimensions. *The Annals of Statistics*, 49(5), 2642–2671. DOI `10.1214/21-AOS2049`.

### B. Laurent and P. Massart (2000)

Adaptive estimation of a quadratic functional by model selection. *The Annals of Statistics*, 28(5), 1302–1338. DOI `10.1214/aos/1015957395`.

### Richard Nickl and Benedikt M. Pötscher (2007)

Bracketing metric entropy rates and empirical central limit theorems for function classes of Besov- and Sobolev-type. *Journal of Theoretical Probability*, 20(2), 177–199. DOI `10.1007/s10959-007-0058-1`.

### Vyacheslav S. Rychkov (1999)

On restrictions and extensions of the Besov and Triebel–Lizorkin spaces with respect to Lipschitz domains. *Journal of the London Mathematical Society*, 60(1), 237–257. DOI `10.1112/S0024610799007723`.

### Espen Sande, Carla Manni and Hendrik Speleers (2020)

Explicit error estimates for spline approximation of arbitrary smoothness in isogeometric analysis. *Numerische Mathematik*, 144(4), 889–929. DOI `10.1007/s00211-019-01097-9`.

### Ziming Shi and Liding Yao (2024)

New estimates of Rychkov’s universal extension operator for Lipschitz domains and some applications. *Mathematische Nachrichten*, 297(4), 1407–1443. DOI `10.1002/mana.202300047`.

### Joel A. Tropp (2015)

An introduction to matrix concentration inequalities. *Foundations and Trends in Machine Learning*, 8(1–2), 1–230. DOI `10.1561/2200000048`.

### Aad W. van der Vaart and Jon A. Wellner (1996)

*Weak Convergence and Empirical Processes: With Applications to Statistics*. Springer, New York. DOI `10.1007/978-1-4757-2545-2`.
