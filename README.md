# Adaptive Hypothesis Testing in Lean

[![Lean](https://github.com/zeqiwu1202/AHTLean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/zeqiwu1202/AHTLean/actions/workflows/lean.yml)

This repository contains Lean 4 proofs for [*Adaptive Hypothesis Testing for Nonparametric Quantile IV Models with Many Endogenous Regressors*](https://arxiv.org/abs/2612.48573) by Chunrong Ai, Xiaohong Chen and Zeqi Wu.

[Statements.lean](AHT/Statements.lean) collects the main results in the order they appear in the paper. Each result number below opens the corresponding page of [arXiv v1](https://arxiv.org/abs/2612.48573v1).

| Paper | Proof guide | Lean statement |
| --- | --- | --- |
| [Theorem 3.1](https://arxiv.org/pdf/2612.48573v1#page=18) | [Minimax lower bounds](docs/LowerBound.md#quantifiers-and-model) | [Finite smoothness](AHT/Statements.lean#L39-L43) · [Infinite smoothness](AHT/Statements.lean#L46-L49) |
| [Theorem 3.2](https://arxiv.org/pdf/2612.48573v1#page=22) | [Uniform size, power and risk](docs/AppendixB/Review.md#size-and-power-in-theorem-32) | [Adaptive test](AHT/Statements.lean#L100-L108) · [Existence](AHT/Statements.lean#L111-L120) |
| [Proposition A.1](https://arxiv.org/pdf/2612.48573v1#page=93) | [A common class of distributions](docs/AppendixAC/Review.md#proposition-a1) | [General supports](AHT/Statements.lean#L152-L157) · [Rectangles](AHT/Statements.lean#L160-L166) |
| [Proposition C.1](https://arxiv.org/pdf/2612.48573v1#page=156) | [Regularized restricted estimation](docs/AppendixAC/Review.md#proposition-c1) | [Approximate minimization](AHT/Statements.lean#L181-L198) |

The [overview](docs/Overview.md) explains how the lower bounds relate to the power of the test. The [result index](docs/Results.md) links both theorems, both propositions and all 22 lemmas to their proofs. The [guide to the paper](docs/Alignment.md#coverage) also covers the applications.

Lean checks the proofs under the stated [model assumptions](docs/Assumptions.md). The [literature guide](docs/Literature.md) lists the eleven results used as explicit hypotheses and explains where each enters the argument.

## Build the proofs

Install Git, curl and elan using the [Lean installation guide](https://lean-lang.org/install/manual/). Open Terminal on macOS or Linux, or PowerShell on Windows, and run the following commands in order.

```sh
git clone https://github.com/zeqiwu1202/AHTLean.git
cd AHTLean
lake exe cache get
lake build AHT
```

If you downloaded a ZIP file, extract it and open a terminal in the folder containing `lakefile.toml`. Start with `lake exe cache get`.

The first build downloads Lean 4.30.0 and precompiled [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.30.0) files. Allow about 15 GB of free space. The build can take tens of minutes and ends with **Build completed successfully**.

## Read a proof

For Theorem 3.2, start with the [three probability bounds](AHT/Statements.lean#L60-L74). The [equivalence proof](AHT/Statements.lean#L76-L96) relates them to the [risk and power functions](AHT/Main/ConditionalMoment.lean#L14-L21) used throughout the library. To inspect the theorem in Lean, open a Lean file in the project and enter

```lean
import AHT

#check AHT.theorem32
#print axioms AHT.theorem32
```

[GitHub Actions](https://github.com/zeqiwu1202/AHTLean/actions/workflows/lean.yml) also checks the supplementary proofs, logical axioms and dependencies. The [library guide](docs/Modules.md#verification) explains how to run these checks locally.

## Citation and license

If you use these proofs, please [cite the paper](CITATION.cff). The code and documentation are available under the [Apache License 2.0](LICENSE).
