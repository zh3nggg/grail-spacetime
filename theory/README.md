# Reproducing the eight companion papers

Use this directory as its own Lean project. The compact reconstruction proof in [lean](../lean) has a separate entry point. Both projects pin Lean 4.37.1 and the same Mathlib snapshot. The projects are checked separately.

The manuscript appendices index 434 distinct declarations across 560 project modules. These include supporting definitions and intermediate results. They are not 434 independent research results. [Gpt.lean](Gpt.lean) imports the 17 maximal modules. [Statements.lean](Statements.lean) checks every listed name and prints its axioms.

## Rebuild

With Elan installed, run the following from this directory. The first step checks the original file bytes, before any tooling can rewrite a manifest.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Gpt
lake env lean -DwarningAsError=true Statements.lean
```

The internal audit used source-matched, independently compiled objects and a combined kernel replay. It also checked the entry modules directly with the pinned compiler. These instructions describe a fresh build for the reader. Our audit reused dependencies and did not time a cold Lake build. File hashes cover source inputs, not machine-specific build products.

## Interpretation

Inspect the hypotheses in each statement. A proof checks the declared mathematical model. Its connection to observational data, prior work and physical interpretation needs separate judgement. In particular, classical stress tensors satisfying sampling bounds need not come from a quantum state. The fixed-span witness bound in the shear paper is a paper deduction from the formal criterion. See [scope and credits](../STATUS.md) for limitations by paper.
