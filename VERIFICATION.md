# Reproducing the order reconstruction theorem

[Paper](projects/plane-waves/order.md) · [Results](README.md#results-at-a-glance) · [Queries](lean/Statements.lean) · [SHA-256 inventory](lean/SHA256SUMS)

## Build

The toolchain is Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The Mathlib version is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Transitive package versions are in the [Lake manifest](lean/lake-manifest.json). From a clean checkout, with Elan installed, run the following in a shell.

```sh
cd lean
lake exe cache get
lake build Grail
lake env lean -DwarningAsError=true Statements.lean
```

`Statements.lean` prints 16 types and the axioms used by their proofs. Each of the 16 reports exactly `propext`, `Classical.choice` and `Quot.sound`. An optional second check on the compiled modules is available with the Lean toolchain.

```sh
lake env leanchecker --verbose Grail
```

A standard installation with `sha256sum` can check the source inventory with `sha256sum -c SHA256SUMS` in the same directory. The inventory assumes LF line endings and UTF-8. It identifies bytes and does not attest mathematical priority.

## Reading the dependency chain

The source is divided into nine consecutive chapters. Each chapter after the first imports its predecessor. The root `Grail.lean` imports the last. The formal declarations use the namespaces `Gravity.Plane` and `Gravity.Parallel`.

| Chapter | Role in the argument | Selected declaration |
| --- | --- | --- |
| [Jacobi](lean/Grail/Order/Jacobi.lean) | Matrix beams, Jacobi fields and exclusion of conjugate endpoints | [`Beam.excludes`](lean/Grail/Order/Jacobi.lean#L893) |
| [Metric](lean/Grail/Order/Metric.lean) | Metric components, signature and oriented cone | [`future_iff_time`](lean/Grail/Order/Metric.lean#L153) |
| [Action](lean/Grail/Order/Action.lean) | Comparison of absolutely continuous curves with extremal arcs | [`reach_order`](lean/Grail/Order/Action.lean#L612) |
| [Thresholds](lean/Grail/Order/Thresholds.lean) | Arrival times, mixed differences and refining a partition | [`network_limits`](lean/Grail/Order/Thresholds.lean#L595) |
| [Calibration](lean/Grail/Order/Calibration.lean) | Changing clocks and recovering the integrated profile locally | [`NearScale.germ`](lean/Grail/Order/Calibration.lean#L513) |
| [Sheets](lean/Grail/Order/Sheets.lean) | Distinguishing the two coordinate directions and the flat exception | [`Interchanged.flat`](lean/Grail/Order/Sheets.lean#L1061) |
| [Stations](lean/Grail/Order/Stations.lean) | Locating the reference sheet and recovering the transverse inner products | [`Alignment.gram`](lean/Grail/Order/Stations.lean#L412) |
| [Topology](lean/Grail/Order/Topology.lean) | Recovering neighbourhoods and the sheet partition from comparisons | [`order_nhds_iff`](lean/Grail/Order/Topology.lean#L874) |
| [Rigidity](lean/Grail/Order/Rigidity.lean) | Dimension, classification, spacetime extension and uniqueness | [`unlabelled_classification`](lean/Grail/Order/Rigidity.lean#L557) |

## What was checked

The nine chapters and the import root compiled in order, with warnings treated as errors, using an isolated project object directory. The external search path supplied the pinned dependencies. The statement file ran against this build. A separate Lean kernel replay used the external imports as its base and inserted the local declarations in dependency order, respecting the parent closure of each module.

| Replay coverage | Count |
| --- | ---: |
| Project modules, including the import root | 10 |
| External modules taken as given | 4,962 |
| Theorems, including generated theorems | 676 |
| Logical definitions | 192 |
| Inductive types, constructors and recursors | 2 + 4 + 2 |
| Logical declarations checked | 876 |

There is one additional executable implementation for `Gravity.Plane.Axis.ctorIdx`. It supplies no logical declaration. A separate axiom audit checks the transitive dependencies of the logical declarations.

The chapters were assembled from a larger development. A comparison of the two independently compiled versions checked 576 retained declaration types, the bodies of all 150 explicitly selected definitions, and the four constructor signatures. The comparison allows changes to private names and the use of different generated proof terms of the same proposition. The proofs themselves were checked by Lean. No equivalence of object files is claimed.

The theorem statements are authoritative for the result. The paper explains the motivation, implications and related work. The replay has no bearing on the completeness of the literature search or the realism of the observation model.
