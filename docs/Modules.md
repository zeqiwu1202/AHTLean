# Guide to the proof library

[Statements.lean](../AHT/Statements.lean) contains the four main results. Importing `AHT` makes these statements and the supporting modules available together.

| Modules under [AHT](../AHT) | Contents and proof guides |
| --- | --- |
| `Core`, `Motivation`, `Consequences` | Model, rates, fixed-dimensional limits and [structural implications](Consequences.md) |
| `External` | [Probability inequalities](UpperBound.md) and their specializations |
| `Examples`, `LowerBound` | [Shape restrictions](Examples.md) and [testing experiments](LowerBound.md) |
| `Common` | [Common class](Common.md), [pairing](Pairing.md), [support transformations](Support.md) and [sieve approximation](Approximation.md) |
| `RES`, `Covariance`, `Geometry` | [Dimension selection, sample Gram matrices and projection spaces](UpperBound.md) |
| `UpperBound`, `Size`, `Power` | [Uniform probability bounds](UpperBound.md), [null approximation](Size.md) and [separated alternatives](Power.md) |
| `Raw`, `Main`, `Computation` | [Observable test, rejection rule, risk bounds and regularization](Main.md) |
| `Guided` | [Guided and unguided instruments](Alignment.md#section-23-instrument-selection-in-quantile-regression) |
| `Applications` | [Demand models](Design.md), [Engel curves](Engel.md) and [symmetry restrictions](Symmetry.md) |

The [result index](Results.md) links each numbered statement to its proof. See [Assumptions](Assumptions.md) for the model and [Literature](Literature.md) for the external hypotheses. The [proof index](proofs.json) records the declarations, source locations and dependencies for the numbered results and supporting arguments.

- `literature_inputs` lists the mathematical results supplied as hypotheses, including fields of assumptions such as `Raw.Published`.
- `indirect_literature_references` lists references reached through other declarations, including fields of shared constructions.

For example, [Lemma A.3](../AHT/LowerBound/Three.lean#L23-L26) uses the boundary case of [Individual](../AHT/LowerBound/Individual.lean#L21-L24). [Lemma A.5](../AHT/LowerBound/Three.lean#L28-L31) requires the Cai–Low bound as a hypothesis.

## Inspect a theorem

Open the project folder in VS Code with the Lean 4 extension. Create a Lean file in this folder and paste the following commands. Place the cursor on each command to see the result in the Lean Infoview.

```lean
import AHT

#check AHT.theorem31_finite
#check AHT.theorem31_infinite
#check AHT.theorem32
#check AHT.theorem32_exists
#check AHT.propositionA1
#check AHT.propositionA1_rectangles
#check AHT.propositionC1

#print AHT.paperConclusion
#print AHT.Raw.Published
#print axioms AHT.theorem32
```

`#check` shows the statement and its hypotheses. For Theorem 3.2, `#print` expands the probability bounds and the seven published results bundled in `Raw.Published`. The command `#print axioms` reports the logical axioms used in the proof. The theorem's hypotheses appear in its type.

## Proposition C.1

The [mixed measure](../AHT/Raw/MixedVolume.lean#L12-L27) counts discrete tuples and integrates over each continuous section with Lebesgue measure. The support has finite positive mass. The [penalty](../AHT/Raw/MixedPenalty.lean#L84-L109) divides the infimum of the integrated squared error by this mass and vanishes when the response has zero sample variance. The same C/n tolerance applies to all selected pairs and feasible competitors. The [implemented coefficient](../AHT/Raw/MixedPenalty.lean#L159-L178) is 9√dₓ/n. The proof uses [a result for general finite measures of positive mass](../AHT/Raw/Approximate.lean#L174-L202).

## Verification

Run the [build commands](../README.md#build-the-proofs) first. The library builds with Lean and Mathlib. The following commands reproduce the additional checks in [GitHub Actions](../.github/workflows/lean.yml).

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/Audit.lean
python3 scripts/claims.py
python3 scripts/test_claims.py
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/AppendixAC.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/AppendixB.lean
```

- [Audit.lean](../scripts/Audit.lean) checks the transitive logical axioms of every declaration in the library. It permits only `propext`, `Classical.choice` and `Quot.sound`, and exports declaration dependencies for the next command.
- [claims.py](../scripts/claims.py) checks the [proof index](proofs.json), the [roles of the assumptions](Assumptions.md#how-the-assumptions-enter-the-proofs) and the proof paths for [Appendices A and C](AppendixAC/paths.json) and [Appendix B](AppendixB/paths.json).
- [test_claims.py](../scripts/test_claims.py) checks that missing definitions, changes to the parameter lists and broken links to the underlying proofs are detected.
- [AppendixAC.lean](../scripts/AppendixAC.lean) and [AppendixB.lean](../scripts/AppendixB.lean) prove supplementary results on the lower bounds, sample matrices and distributional approximations.

The two Python commands use only the standard library and require Python 3.9 or later. On Windows, use `py -3` in place of `python3` if needed.
