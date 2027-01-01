# GRAIL

**Gravity and Relativity through Axioms, Inference and Limits**

A [FORGE](https://github.com/zh3nggg/FORGE) project. How much spacetime geometry can one recover from the record of which events can send signals to which others?

[Research](#research) · [Results at a glance](#results-at-a-glance) · [Lean sources](lean) · [Verification](VERIFICATION.md) · [Corrections](CORRECTIONS.md)

[Research map](https://zh3nggg.github.io/grail-spacetime/#research/order) · [Lean imports](https://zh3nggg.github.io/grail-spacetime/#lean/Grail.Order.Rigidity) · [Scope and review](STATUS.md)

[![Research connections](docs/research.svg)](https://zh3nggg.github.io/grail-spacetime/#research/order) [![Direct Lean dependencies](docs/lean.svg)](https://zh3nggg.github.io/grail-spacetime/#lean/Grail.Order.Rigidity)

For offline use, open [docs/index.html](docs/index.html) locally. Unnamed points retain their position in the research programme without disclosing unpublished results. A dashed contextual connection carries no claim of proof dependence.

[Publication history](HISTORY.md) · [Source and text licences](LICENSE)

## Research

### Plane waves

[Can three sheets determine a plane wave?](projects/plane-waves/order.md) studies exact causal comparisons between events on a small transverse array. In four spacetime dimensions the array occupies three complete two-dimensional sheets. Observers know the shape and scale of the array but receive neither coordinates nor a partition of the events into sheets.

Our proof recovers the sample topology first. Short causal comparisons then identify the transverse frame and the metric. Outside the flat case they fix a common phase coordinate up to a positive affine transformation. Arbitrarily distant focusing is allowed.

## Results at a glance

| Question | Conclusion and essential assumptions | Proof |
| --- | --- | --- |
| Can one recover the topology from comparisons? | For a continuous symmetric Brinkmann profile and any transverse subset with complete sheets, the order determines the subspace topology. Totally disconnected sites give the sheet partition. | L · [`order_nhds_iff`](lean/Grail/Order/Topology.lean#L874), [`OrderMatch.sites`](lean/Grail/Order/Topology.lean#L1006) |
| Is the dimension visible? | With the standard array consisting of the origin and one unit vector on each transverse axis, any order isomorphism forces the same dimension. | L · [`OrderMatch.dimension`](lean/Grail/Order/Rigidity.lean#L224) |
| Does the order determine the plane wave? | For the standard array in positive transverse dimension, each unlabelled order isomorphism extends uniquely to an isometry. The longitudinal coordinates may exchange only in the flat case. | L · [`unlabelled_classification`](lean/Grail/Order/Rigidity.lean#L557) |
| Is the extension forced outside the sample? | For a given profile, the sampled past separates every pair of events if the transverse sites affinely span the transverse space. For the standard array this gives uniqueness among all functions preserving and reflecting comparisons from the sample. | L · [`past_separates`](lean/Grail/Order/Rigidity.lean#L490), [`unique_order_extension`](lean/Grail/Order/Rigidity.lean#L545) |

## Verification

**L** denotes a Lean theorem in the stated mathematical model. [Reproduction steps and proof map](VERIFICATION.md) give the pinned toolchain, exact assumptions, dependency chain and kernel checks. This is a mathematical inverse problem using infinite, exact records.

## Authorship and review

Project direction and publication decisions belong to [zh3nggg](https://github.com/zh3nggg). OpenAI's Codex agents developed the proofs, the Lean formalisation, the expository text and the independent computational checks. Separate AI-assisted review covered scope, possible counterexamples and relevant prior work. This work has not undergone external peer review.

Corrections, overlooked references and improvements are welcome. See the [correction policy](CORRECTIONS.md) and [references in the paper](projects/plane-waves/order.md#7-scope-and-prior-results).

Code is licensed under [Apache 2.0](LICENSE-CODE). Text and figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [scope and attribution](LICENSE).
