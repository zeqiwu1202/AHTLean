# Appendix B and Theorem 3.2

Theorem 3.2 gives uniform bounds on size, power and risk. It uses B.1–B.17, measurable directions and restricted minimizers at selected dimensions.

The [detailed argument](Arguments.md) follows the argument in the paper. The [proof paths](paths.json) trace how the main proof and the individual lemmas use the intermediate results.

## Sample matrices, grid and probability conventions

1. **Gram matrices and B.4.** Step 1 adds εI to each singular full Gram for ε>0. The implementation takes ε=10⁻⁸. Take the retained block from that same instrument matrix, even if its leading block alone was invertible. `B_formula` and `B_orthogonal` hold on every sample. B.4(i) concentrates the original matrices. For each η>0, `no_adjustment` gives one N such that for n≥N and each P, all three original Grams are invertible across its upper grid with probability ≥1−η. The regular event includes the index that stops the scan. It works for all ε>0 at once. Measurable rules that agree on this event have the same asymptotic bounds, with the same separation multiplier. These statements concern exact real arithmetic. [Adjustment and transfer](../../AHT/Raw/AdjustmentGuarantees.lean#L102-L184) · [AHT.Raw.Adjustment 31–68](../../AHT/Raw/Adjustment.lean#L31-L68) · [AHT.Raw.Observed 32–54](../../AHT/Raw/Observed.lean#L32-L54) · [AHT.Raw.Pair 18–46](../../AHT/Raw/Pair.lean#L18-L46) · [No adjustment on the upper grid](../../scripts/AppendixB.lean#L278-L297)
2. **Upper grid.** It contains the crossing by definition and the random grid with probability tending uniformly to one. The size bound accounts for localization failure. For nondecreasing K and a nonempty candidate set, cardinality equals the first trigger index or the last index plus one in the absence of a trigger. [Scan cardinality](../../scripts/AppendixB.lean#L36-L83)
3. **Fits in B.11.** Apply Step 2 at every candidate pair with K<n. The proof retains each selected minimizer and uses exact unpenalized minimizers elsewhere. The extension preserves rejection on every sample and gives zero objective slack in B.11. [AHT.Main.Selected 34–54](../../AHT/Main/Selected.lean#L34-L54) · [Exact extension](../../AHT/Main/Selected.lean#L120-L152) · [Size under exact minimization](../../AHT/Main/ConditionalMoment.lean#L50-L85)
4. **Strict widths in B.7.** For conditional density bound B, take η=εᵖ/(1+B) for p=1,2. The strict_width lemma gives Bη<εᵖ in both cases. Reverse endpoints for negative weights. [AHT.External.Empirical 39–46](../../AHT/External/Empirical.lean#L39-L46) · [Bracket widths](Arguments.md#bracketing-and-expectation-bounds) · [AHT.UpperBound.Entropy 52–80](../../AHT/UpperBound/Entropy.lean#L52-L80) · [Strict widths](../../scripts/AppendixB.lean#L266-L268)
5. **Suprema in B.12.** Fix P, a true h and a pair from its upper grid. Take the supremum in t, sum over this grid and only then take suprema in h and P. The geometric bound is common to both. [AHT.Size.StandaloneSupremum 15–47](../../AHT/Size/StandaloneSupremum.lean#L15-L47)
6. **Infinite smoothness in B.17.** Replace logarithmic entropy by exponent 1/(2w), preserving the eventual maximum of the three rates. B17_bounded supplies a common endpoint bound across levels and the enlarged class. [Bounded endpoints](../../scripts/AppendixB.lean#L140-L175)

## Model assumptions

Write w=p_w/d_w, v=1/w, q=d_R/p_R and a₀=a/d_x. Here q denotes the entropy exponent. The weight vector in B.7 and the chi-square quantile are separate objects.

|Object|Conditions used in Lean|
|---|---|
|Model and sample|Fix τ∈(0,1) and score 1{Y≤φ(X)}−τ. Conditional means given W belong to L² on the observation space. Pullback preserves their norm. Use n independent observations from one law and the same rule for all P. The fit takes no law parameter. [AHT.Core.Quantile 12–31](../../AHT/Core/Quantile.lean#L12-L31) · [AHT.Core.Quantile 58–70](../../AHT/Core/Quantile.lean#L58-L70) · [AHT.Core.Testing 85–104](../../AHT/Core/Testing.lean#L85-L104) · [AHT.Raw.System 66–73](../../AHT/Raw/System.lean#L66-L73) |
|Identification and separation|Index by laws admitting at least one solution with H₀⊆H. No point identification is required. A nonempty restricted sieve gives nonempty H₀. The null requires one restricted zero moment. The alternative gives an inclusive lower bound for every restricted function without attainment. [AHT.Core.Model 11–45](../../AHT/Core/Model.lean#L11-L45) · [Null and alternative classes](../../AHT/Statements.lean#L76-L96) |
|Densities|Marginal densities and bounded supports enter the lower bound. The upper bound uses a jointly measurable conditional density bounded by B with each section normalized and disintegration almost everywhere. On exceptional sections use density B on [0,1/B] for B>0. This version choice is part of the mathematical comparison. Continuity, positive lower bounds and independence of X and W are unnecessary. [AHT.Core.Density 26–37](../../AHT/Core/Density.lean#L26-L37) |
|Functions|Measurable representatives of the fixed dictionaries support pointwise bracketing and arbitrary sample evaluation. Taking prefixes of one sequence gives consistency. X is nonempty. The upper proof makes no further use of square integrability of H or density of the sieve union. [AHT.Raw.System 39–47](../../AHT/Raw/System.lean#L39-L47) |
|Dimensions|Set d=d_x, e=d_{x,ex} and d−e=d_{x,en}. The dyadic start and J_R rounding agree because the outer maximum already includes J≥1. Use K>J, 1≤r<J and r at least a fixed fraction of J. Any admissible fraction works. Fix ρ₀∈(0,1) for the proof. [AHT.RES.Start 23–26](../../AHT/RES/Start.lean#L23-L26) · [AHT.Size.Comparator 12–22](../../AHT/Size/Comparator.lean#L12-L22) · [AHT.RES.Scan 8–57](../../AHT/RES/Scan.lean#L8-L57) |
|Geometry|Scan.a=a₀. For every positive J require K≤DJ and c≤σ J^(a₀)≤B. At scanned pairs σ is the least gain of the transposed whitened cross matrix. Use a common smaller lower constant for VB and σ. Positive definite population Grams give whitened squared envelopes O(J), O(K) under the leverage assumptions. No uniform raw eigenvalue bound is required. Conditions cover all accessible pairs. [AHT.Raw.Primitives 23–35](../../AHT/Raw/Primitives.lean#L23-L35) · [AHT.Raw.Primitives 45–51](../../AHT/Raw/Primitives.lean#L45-L51) |
|Directions|An isometry represents a transposed row basis. At full row rank the first J right singular vectors span the unique row space. Measurable maximizing choices allow ties without continuity. A measurable rule is also constructed. The spherical motivation's continuity condition is separate. [AHT.Raw.Universal 16–44](../../AHT/Raw/Universal.lean#L16-L44) · [AHT.Raw.Observed 100–112](../../AHT/Raw/Observed.lean#L100-L112) |
|Entropy|Take q∈[0,4/3], with log(e/ε) at q=0 for 0<ε≤1. Each restricted score sieve for k≥1 is pointwise measurable. Finitely many bounded width-one brackets give a uniform envelope. B.17 extends the property to the enlarged class. [AHT.Computation.Penalty 14–30](../../AHT/Computation/Penalty.lean#L14-L30) · [AHT.Raw.Test 26–34](../../AHT/Raw/Test.lean#L26-L34) · [Brackets and endpoints](../../scripts/AppendixB.lean#L112-L175) |
|Approximation|The projection bound covers all laws, null candidates and K≥1. Use K=r(J). Under null laws alone the nested nonempty sieves have moment infimum ≤C k^(−3/4). Choose a common deterministic comparator within k^(−3/4) for all dimensions. [AHT.Raw.Test 31–34](../../AHT/Raw/Test.lean#L31-L34) · [AHT.Raw.Span 66–84](../../AHT/Raw/Span.lean#L66-L84) · [AHT.Size.Comparator 43–60](../../AHT/Size/Comparator.lean#L43-L60) · [AHT.Main.Size 83–103](../../AHT/Main/Size.lean#L83-L103) |
|Statistic|For α∈(0,1), minimize the full squared mean before removing diagonals. Use ordered pairs and denominator nτ(1−τ)√J. Adjust by the realized count and reject strictly above the critical value. A given rule needs measurable rejection and eventual exact minimization on selected pairs. A countable subclass realizes the finitely many attainable score patterns on each sample, yielding a measurable choice. [AHT.Main.Rule 23–41](../../AHT/Main/Rule.lean#L23-L41) · [AHT.RES.Critical 28–34](../../AHT/RES/Critical.lean#L28-L34) · [AHT.Raw.Theorems 43–54](../../AHT/Raw/Theorems.lean#L43-L54) · [AHT.Raw.Universal 70–86](../../AHT/Raw/Universal.lean#L70-L86) |
|Separation|Take the maximum of (√log log n/n)^(2w/(4w+1)), n^(−1/(2+min(q,v))) and n^(−1/(1+q)). Require w>3/4+a₀ and allow q=4/3. At q=0 the effective exponent 1/(2w) preserves the eventual maximum and comparator rate. [AHT.Core.AdaptiveRate 10–25](../../AHT/Core/AdaptiveRate.lean#L10-L25) · [AHT.Power.SelectedRates 15–65](../../AHT/Power/SelectedRates.lean#L15-L65) |

### Probability quantifiers

- For each ε>0 there is an N such that for all n≥N and every P∈Sₙ the failure probability is ≤ε. Both P and Sₙ may vary with n. Constants may depend on fixed smoothness, including the distance from a critical exponent. [Uniformity](../../scripts/AppendixB.lean#L99-L105)
- For B.10 choose the tolerance before the fixed multiplier and N. B.11 and B.16 hold for every positive multiplier. In B.14–B.16, N can depend on large fixed M. Simultaneous sieve bounds differ from fixed-direction bounds. [Size](Arguments.md#controlling-size) · [Power and risk](Arguments.md#power-and-risk) · [Linear term](Arguments.md#lemma-b15-the-linear-term)
- For arbitrary failure sets, `measureReal` gives real-valued outer measure. It agrees with probability on measurable events. Outer bounds alone do not establish measurability of uncountable intermediate suprema. Final rejection has an explicit measurability proof or hypothesis. [AHT.Main.Rule 32–41](../../AHT/Main/Rule.lean#L32-L41) · [Measurable test](../../AHT/Statements.lean#L111-L120)
- Inserting one in a nonempty power infimum preserves it. An empty alternative gives power one and miss probability zero. An empty null gives size zero. The paper leaves this convention implicit. Extended-real infima instead require eventual nonemptiness or a probability convention. [Nonempty alternatives](../../scripts/AppendixB.lean#L86-L96) · [Probability conventions](../../AHT/Statements.lean#L60-L74)
- For a given measurable test, `theorem32` expresses `Guarantees` using rejection and acceptance probabilities, P₀, P₁, limsup, sup and inf with one M. The result `theorem32_exists` constructs a test from the primitives and published inputs. Rename M/c_W once after B.13–B.14. [Theorem 3.2](../../AHT/Statements.lean#L60-L120) · [Choice of multiplier](Arguments.md#power-and-risk)

## Lemmas and proofs

Each entry links to the Lean proof and the corresponding part of the step guide.

### B.1 Crossing and endpoint

The dimension and singular value bounds give a crossing, J⁺<n, j⁺≍log n and a vanishing endpoint error uniformly. The ratio diverges at J≍n. A qualifying dimension near √n ensures K<n through the first crossing. The main theorem uses the crossing, order and upper bound directly.

[AHT.RES.Endpoint 100–116](../../AHT/RES/Endpoint.lean#L100-L116) · [Detailed argument](Arguments.md#lemma-b1-the-crossing-index)

### B.2 Fixed buffer

Use the factor 2^(−(1+a/d_x)b) to choose one positive integer b before N, independently of P. The lower grid uses i<j⁻ and j⁺/j⁻→1 uniformly. Adequate gives the sufficient buffer condition.

[AHT.RES.Buffer 89–95](../../AHT/RES/Buffer.lean#L89-L95) · [Detailed argument](Arguments.md#lemma-b2-a-lower-grid)

### B.3 Row spaces

For two full-row-rank matrices use orthonormal row bases. Transposing preserves both distance identities and the perturbation bound with the perturbed minimum singular value in the denominator. Squaring the projection difference gives two orthogonal blocks. Ties and distance one are allowed.

[AHT.UpperBound.RowSpace 84–90](../../AHT/UpperBound/RowSpace.lean#L84-L90) · [Detailed argument](Arguments.md#lemma-b3-projection-distance)

### B.4 Matrices and localization

Apply matrix Bernstein under the geometry, population Gram, leverage and sampling conditions. One event gives four errors, two localization bounds and dimensionwise orthogonal alignment uniformly over laws and the upper grid. Bound relative Gram roots and inverse roots spectrally. Rotate, perturb singular values and use the unique overlap polar factor with its √2 bound. On this event the unadjusted Gram matrices are positive definite. The [cutoff and rejection argument](../../AHT/Raw/AdjustmentGuarantees.lean#L49-L94) uses agreement of singular values up to and including the first trigger, then agreement of the statistics at selected pairs.

[AHT.RES.MatrixEvent 37–43](../../AHT/RES/MatrixEvent.lean#L37-L43) · [Detailed argument](Arguments.md#lemma-b4-sample-matrices)

### B.5 Projection bound

The dictionary construction gives whitened prefix inclusion. Apply approximation at K=r for every φ∈H₀ and take infima over nonempty restricted sieves. For r≥bJ replace C_W by C_W b^(−w), keeping c_W. No attainment is required.

[AHT.UpperBound.Bridge 39–56](../../AHT/UpperBound/Bridge.lean#L39-L56) · [Detailed argument](Arguments.md#lemma-b5-bounds-on-the-upper-grid)

### B.6 Strips and conditional moments

Bounded conditional density and W-measurable isotropic instruments give two weighted strip bounds per fixed v and an L²(X) Lipschitz inequality for arbitrary φ,ψ. Whitening and orthogonal rows give isotropy. The main proof uses separate strip, moment and feature increment results.

[AHT.UpperBound.MarginalOverlap 33–44](../../AHT/UpperBound/MarginalOverlap.lean#L33-L44) · [Detailed argument](Arguments.md#lemma-b6-score-increments)

### B.7 Weighted thresholds

Fix constants before P, the subclass, weights, n,L,t and v with n,L,t≥1. Scalar bounds apply to fixed directions in three q regimes. Vector bounds cover the sieve, retaining the logarithm at q=1. Condition on selection patterns and counts, omitting empty groups. The ordered subsample given its count has the conditional product law on each measurable event. Use the strict widths above. [Conditional sample law](../../scripts/AppendixB.lean#L305-L374)

[AHT.UpperBound.WeightedThreshold 51–96](../../AHT/UpperBound/WeightedThreshold.lean#L51-L96) · [Detailed argument](Arguments.md#lemma-b7-weighted-thresholds)

### B.8 Quantiles

For fixed α>0 the maximum includes j⁺ and divides the level by j⁺. Eventually eight works for every law. The chi-square Chernoff argument yields the Laurent–Massart bound. At x=log(j⁺/α), strict survival monotonicity covers equality.

[AHT.Size.Reference 65–80](../../AHT/Size/Reference.lean#L65-L80) · [Reference quantiles](Arguments.md#lemma-b8-reference-quantiles)

### B.9 Anti-concentration

For eventual ηₙ≥0 with ηₙ√log log n→0 sum j⁺+1 terms with denominator j⁻. Include ηₙ=0. Average density over length 1/√log log n to the right of the critical point, then integrate over the band. The main theorem sums shifted marginal tails directly.

[AHT.Size.Reference 151–162](../../AHT/Size/Reference.lean#L151-L162) · [Detailed argument](Arguments.md#lemma-b9-shifted-tails)

### B.10 Transfer for a fixed candidate

Given C₀ choose a common multiplier and N before null laws and deterministic φ with small full coefficients. Maximize only over dimensions. The transposed instrument vector acts by the Euclidean inner product in B.10 and B.11. Bound matrices first, then take second moments. B.11 applies the result to its fixed comparator for each P,n.

[AHT.Size.StandaloneTransfer 84–100](../../AHT/Size/StandaloneTransfer.lean#L84-L100) · [Detailed argument](Arguments.md#lemma-b10-replacing-the-sample-matrices)

### B.11 Restricted fit

Nonempty nested sieves and the infimum give one comparator. Fit at all eligible pairs. The uniform positive-part bound holds at every positive scale. One auxiliary array gives the required marginals for each witness. Two affine pieces transform independent uniforms into U* with conditional uniformity, indicator recovery at p and the stated mismatch probability, including p=0,1. Apply Cauchy–Schwarz to the sum of squares before Markov. Dimensions need no independence. Primitive conditions imply SmoothClass.

[AHT.Size.StandaloneFit 59–70](../../AHT/Size/StandaloneFit.lean#L59-L70) · [Detailed argument](Arguments.md#lemma-b11-comparing-restricted-fits)

### B.12 Marginal approximation

Use geometry, population whitening and leverage. Sum marginal suprema over each P-specific grid before taking suprema over true h and P. The calculation gives variance 2(n−1)/n and fourth moment counts 288 and 1152. Derive the Gamma MGF and represent χ²_J by J independent χ²₁ variables. Mean one, variance two and finite absolute third moment yield error ≤C/√J against N(0,2) via iid Berry–Esseen. [AHT.Size.ChiSum 76–128](../../AHT/Size/ChiSum.lean#L76-L128) · [AHT.External.ChiSquare 14–33](../../AHT/External/ChiSquare.lean#L14-L33) · [AHT.Size.StandaloneMarginal 44–68](../../AHT/Size/StandaloneMarginal.lean#L44-L68)

[AHT.Size.StandaloneSupremum 26–47](../../AHT/Size/StandaloneSupremum.lean#L26-L47) · [Detailed argument](Arguments.md#lemma-b12-marginal-approximation)

### B.13 Dimension for power

Choose the first J≥δ^(−v). Uniform constants precede M and the laws separated by Mδ/c_W. Selection, signal, critical values and two remainders with arbitrary fixed logarithmic powers enter separately. The strict margin requires w>3/4+a₀.

[AHT.UpperBound.SelectedPair 39–55](../../AHT/UpperBound/SelectedPair.lean#L39-L55) · [Detailed argument](Arguments.md#lemma-b13-selecting-a-dimension)

### B.14 Lower bound for the feasible statistic

Take c=1/16 independently of M. For each fixed M≥M₀ one event of uniformly high probability covers every feasible candidate. When p_R/d_R≤w bound the diagonal directly. For strict inequality in the opposite direction, diagonal_limit proves nδ²/J→0 at the actual dimension. Use the ordered off-diagonal expansion there. [Diagonal term](../../scripts/AppendixB.lean#L201-L254)

[AHT.Raw.Fluctuations 32–34](../../AHT/Raw/Fluctuations.lean#L32-L34) · [Detailed argument](Arguments.md#lemma-b14-a-lower-bound-for-every-feasible-fit)

### B.15 Linear term

When p_R/d_R>w the signal is positive and the ratio is at most 1/4 uniformly for large fixed M. Choose directions before sampling. Apply B.7(ii) to K whitened instruments at t=K before projection. Since K≥J≥4log n failure is ≤n⁻⁴. Polynomial growth absorbs the logarithm for q=1. Terminal width δ²√(n/J)/log n leaves O(δ²/log n). After division by the squared radius the leading term is O((M−C)^(−1−q/2)). Set u=4log n and sum 2exp(−u)+n⁻⁴ over O(log n) shells. [Shell bound](../../scripts/AppendixB.lean#L258-L263)

[AHT.Raw.Fluctuations 37–53](../../AHT/Raw/Fluctuations.lean#L37-L53) · [Detailed argument](Arguments.md#lemma-b15-the-linear-term)

### B.16 Degenerate quadratic term

Set q=d_R/p_R and v=d_w/p_w. For 1≤q<v, selected_quadratic_absolute bounds the absolute value uniformly over the sieve at the selected dimension. For 0<q<min(1,v) control the negative part. Both use η≤w<2η at their respective widths. Allocate (2log 5+1)√J, K(J) and (D+1)η^(−q) to blocks, vectors and endpoints in the rough case, where D bounds entropy. Use 3log n for omitted-row directions and coordinates and C₁x(1+η_k^(−q)) for increments in the smooth case. Both use one whitened dictionary and orthonormal rows. The two independent copies Z₁ and Z₂ have joint law P ⊗ P. Integrate the B.7(i) tail for Aᵀv. Apply B.7(ii) before projection. For fixed Zᵢ apply B.7(i) to the remaining observations, integrate over Zᵢ and take unions over directions and coordinates on the enlarged class. [AHT.Raw.Fluctuations 90–123](../../AHT/Raw/Fluctuations.lean#L90-L123) · [AHT.Power.LocalScalar 116–144](../../AHT/Power/LocalScalar.lean#L116-L144) · [AHT.Power.DictionaryTail 41–129](../../AHT/Power/DictionaryTail.lean#L41-L129) · [AHT.Power.ConditionalLeave 51–139](../../AHT/Power/ConditionalLeave.lean#L51-L139) · [AHT.Power.PaperWidths 43–84](../../AHT/Power/PaperWidths.lean#L43-L84) · [AHT.Power.CanonicalFailure 42–105](../../AHT/Power/CanonicalFailure.lean#L42-L105) · [AHT.Power.AdaptiveCanonical 37–91](../../AHT/Power/AdaptiveCanonical.lean#L37-L91)

[AHT.Raw.Fluctuations 57–79](../../AHT/Raw/Fluctuations.lean#L57-L79) · [Detailed argument](Arguments.md#lemma-b16-the-quadratic-term)

### B.17 Nested brackets

For nonempty restricted subclasses of H₀ choose constants before the subclass, depth and ε. Realized histories yield nonempty nested nodes with the required cardinality and width. Adding all endpoints preserves entropy order. A finite width-one cover supplies the envelope for `B17_bounded`. Convert q=0 first. [Bounded endpoints](../../scripts/AppendixB.lean#L140-L175)

[AHT.Power.BracketEntropy 170–196](../../AHT/Power/BracketEntropy.lean#L170-L196) · [Detailed argument](Arguments.md#lemma-b17-nested-brackets)

## Size and power in Theorem 3.2

**Size.** Fix P∈P₀ and a true h. On the B.4 event the selected grid lies in the upper grid and its count is between j⁻ and j⁺. Critical values are at least those adjusted by j⁻. Take η=(log log n)^(−3/4) in B.11. The finite_size bound adds both exceptional probabilities and the marginal tails of the starred variables at thresholds shifted down by η. Marginal equality suffices. The B.12 errors sum to o(1), the B.9 correction vanishes with η√log log n and α(j⁺+1)/j⁻→α. [AHT.Size.Rejection 89–111](../../AHT/Size/Rejection.lean#L89-L111) · [Size bound](Arguments.md#controlling-size)

**Power and risk.** B.13 controls selection, critical values and signal ≥(M−C)δ. B.14 gives c n‖μ°‖²/√J for every feasible function. With c=1/16 take M>C so c(M−C)²/2>8 before choosing n. On the intersection the selected fit strictly exceeds the critical value. Use M/c_W as the theorem constant. Combine vanishing worst-case miss probability with the size limsup. [AHT.UpperBound.SelectedPair 23–37](../../AHT/UpperBound/SelectedPair.lean#L23-L37) · [Probability conventions](../../AHT/Statements.lean#L60-L74)

**Exponents.** B.15 uses 2−q−v/2>0 for q≥1. The rough branch in B.16 takes η≍δ^(2(v−q))/(log n)² and requires 2q(1+q)−(1+2q)v>0. At v=4/3 this equals 2(q−1)(3q+2)/3, so q=1 needs v<4/3. The smooth width η≍√(n/J)δ²/log n gives exponent (3q−2)²/12+(4/3−v)(2+3q)/4, positive even at q=2/3. [Shell bounds](Arguments.md#summing-over-shells) · [Block bounds](Arguments.md#block-bounds) · [Terminal rate](Arguments.md#the-terminal-rate) · [Exponent bounds](../../scripts/AppendixB.lean#L178-L199)

### Unguided instruments

The rule in [Remark 2.4](https://arxiv.org/pdf/2612.48573v1#page=12) uses the first J instruments and the same RES scan. Its J-dimensional Gram is the leading block of the full instrument Gram from Step 1. The first r instruments remain in the population span, so B.5 applies with the same approximation assumption. The fixed span in sample coordinates is the image of the population span under the relative Gram factor. The projector perturbation bound gives B.4(iii) without any extra lower bound on the J-dimensional prefix. Theorem 3.2 then gives the same separation rate for the two rules.

[Instrument identities](../../AHT/Guided/Direct/Rule.lean#L33-L59) · [Prefix inclusion](../../AHT/Guided/Direct/Guarantees.lean#L20-L58) · [Projector bound](../../AHT/Covariance/Pair.lean#L76-L95) · [Uniform guarantees](../../AHT/Guided/Direct/Guarantees.lean#L133-L162)

### Dependencies of the main theorem

The [proof of Theorem 3.2](../../AHT/Raw/Universal.lean#L70-L84) uses at least one indexed result for each of twelve lemmas. For the other five lemmas it uses the components below. Each [path](paths.json) follows references in declaration bodies, including type annotations.

|Lemma|Components used in the proof|Dependency paths|
|---|---|---|
| B.1 | found, order and uniform_cap supply crossing and growth bounds. The endpoint limit is separate. | [Paths](paths.json#L2) |
| B.2 | exists_buffer, Adequate.below and close give the buffer, lower margin and ratio limit. | [Paths](paths.json#L118) |
| B.6 | weighted_strip, moment_lipschitz and increment_feature control strips, moments and increments. The full marginal inequality is separate. | [Paths](paths.json#L480) |
| B.9 | ready, band_bound and shifted bound each shifted tail before summation. | [Paths](paths.json#L667) |
| B.13 | selection_of_law, selected_signal, selected_small, selected_critical, Geometry.signal and Model.selected give selection, signal, critical values and rates. | [Paths](paths.json#L1125) |

### Published inputs

Seven fields from seven sources enter as explicit parameters. See [AHT.Raw.Theorems 17–39](../../AHT/Raw/Theorems.lean#L17-L39) for the types.

|Input|Form and conditions|
|---|---|
| Bousquet (2002), Theorem 2.3, p. 498 | Center the countable class and divide by its envelope. For absolute values ≤1 the variance term is nσ²+2E Z and the linear term is t/3. Absorb the mean cross term in B.7. [AHT.External.Empirical 27–37](../../AHT/External/Empirical.lean#L27-L37) |
| Han (2021), Theorem 2.1(1) | For q>1 take p=σ=1. Use strict brackets and log(max(e,N)). The small-scale bound is Lε^(−q) for 0<ε≤1. Lean uses max(1,Lε^(−q)) for all ε>0. See the [scale convention](../UpperBound.md#bracketing) and [proof of the transfer](../../AHT/External/Empirical.lean#L51-L85). |
| van der Vaart and Wellner (1996), Lemma 2.14.3, p. 241 | Use p=1, L²(P) brackets, a countable class and one cell of diameter at most 2. [The input](../../AHT/External/Empirical.lean#L99-L115) is one-sided. [The two-sided deduction](../../AHT/External/Bracketing.lean#L25-L78) gives Han (2021), (2.6), at σ=1 and γ=1/(2√N) for N≥1. The empty cell is separate. |
| Tropp (2015), Theorem 6.1.1, p. 76 | Control both variance directions for centered rectangular matrices. Individual envelope and variance have order J. Multiply the variance bound by n and include both dimensions. [AHT.External.Tropp 13–25](../../AHT/External/Tropp.lean#L13-L25) |
| Döbler (2024), Corollary 2.2 | Compare the standardized degenerate order-two statistic with the [standard normal CDF](../../AHT/Size/Normal.lean#L41-L45). Require a finite fourth moment. The bound is 12√(absolute fourth moment gap from 3)+38/√n. An ordered sum doubles the unordered sum. Scale both moments accordingly. [AHT.Size.DeJong 55–66](../../AHT/Size/DeJong.lean#L55-L66) · [Marginal approximation](Arguments.md#lemma-b12-marginal-approximation) |
| Classical iid Berry–Esseen | Fix a nondegenerate real law with finite third absolute moment. Its constant is uniform in sample size and threshold. Lean proves the χ²₁ moments and convolution. [AHT.External.ChiSquare 14–33](../../AHT/External/ChiSquare.lean#L14-L33) |
| Giné and Nickl (2016), Theorem 3.4.8, pp. 175–176 and 180 | Apply the unordered one-sided exp(1−t) bound to H and −H. Use upper bounds √n B, n C and n D. Two sums of L² norms bounded by √n suffice for the operator term. Scale by 2/n. [AHT.External.Canonical 11–27](../../AHT/External/Canonical.lean#L11-L27) · [AHT.External.Canonical 66–89](../../AHT/External/Canonical.lean#L66-L89) |

Lean derives singular value perturbation, orthogonal alignment, chi-square tails and strip counts. In B.16, D²=D and an MGF argument give the one-sided Bernstein bound with denominator 2(ED²+η/3). [AHT.Power.Bernoulli 70–116](../../AHT/Power/Bernoulli.lean#L70-L116) · [AHT.Power.TerminalBands 88–125](../../AHT/Power/TerminalBands.lean#L88-L125) · [Whitening](Arguments.md#whitening-and-alignment) · [Reference quantiles](Arguments.md#lemma-b8-reference-quantiles) · [Endpoint bounds](Arguments.md#bounds-at-the-bracket-endpoints)

## Verification

The [supplementary proofs](../../scripts/AppendixB.lean) cover the matrix identities, grid bounds and the probability statement of Theorem 3.2. See the [verification instructions](../Modules.md#verification) for the library and its dependency checks.
