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

* [How many emitters determine a plane wave?](projects/plane-waves/arrays.md)

### Optical focusing

* [Which endpoint samples force focusing?](projects/optics/sampling.md)
* [Which sampled eigenvalues force conjugate points?](projects/optics/ranks.md)
* [Which changes of affine origin can hide a negative spectrum?](projects/optics/origins.md)
* [Which affine origins give positive or zero readings?](projects/optics/pairs.md)
* [How much shear can a short window hide?](projects/optics/windows.md)

### Averaged energy

* [How fast may a tube around a light ray narrow?](projects/energy/tubes.md)
* [What can timelike sampling tell us about one light ray?](projects/energy/boosts.md)
* [What can timelike observers recover from a conserved shell?](projects/energy/shells.md)
* [How many energy moments must vanish?](projects/energy/decay.md)

## Results at a glance

| Question | Conclusion and essential assumptions | Proof |
| --- | --- | --- |
| Can one recover the topology from comparisons? | For a continuous symmetric Brinkmann profile and any transverse subset with complete sheets, the order determines the subspace topology. Totally disconnected sites give the sheet partition. | L · [`order_nhds_iff`](lean/Grail/Order/Topology.lean#L874), [`OrderMatch.sites`](lean/Grail/Order/Topology.lean#L1006) |
| Is the dimension visible? | With the standard array consisting of the origin and one unit vector on each transverse axis, any order isomorphism forces the same dimension. | L · [`OrderMatch.dimension`](lean/Grail/Order/Rigidity.lean#L224) |
| Does the order determine the plane wave? | For the standard array in positive transverse dimension, each unlabelled order isomorphism extends uniquely to an isometry. The longitudinal coordinates may exchange only in the flat case. | L · [`unlabelled_classification`](lean/Grail/Order/Rigidity.lean#L557) |
| Is the extension forced outside the sample? | For a given profile, the sampled past separates every pair of events if the transverse sites affinely span the transverse space. For the standard array this gives uniqueness among all functions preserving and reflecting comparisons from the sample. | L · [`past_separates`](lean/Grail/Order/Rigidity.lean#L490), [`unique_order_extension`](lean/Grail/Order/Rigidity.lean#L545) |
| [Tapering tubes](projects/energy/tubes.md) | In a fixed Brinkmann chart the aperture admits a sharp two-point test for forcing focusing on the generic axis. For positive, even, nonincreasing widths the criterion is unbounded R²W(R). | L · [`classification`](theory/Gpt/GravityAuditTubeClassification.lean#L49) |
| [Optical dissipation](projects/optics/sampling.md) | A two-sided covering test characterises when sampled trace integrals force focusing. | L · [`detects_iff`](theory/Gpt/GravityWitness.lean#L117) |
| [Tidal eigenvalues](projects/optics/ranks.md) | A classification by spectral rank and six types of control determines when sampled data force conjugate points. | L · [`rank_dichotomy`](theory/Gpt/GravityAuditDichotomy.lean#L37) |
| [Affine origins](projects/optics/origins.md) | Without conjugate points, the origins giving a strictly positive lower limit at a fixed spectral rank form exactly the class of Fσ null sets. One fixed schedule suffices for all constructions. The waves violate the null energy condition. | L · [`origin_classification`](theory/Gpt/GravityAuditOriginTheorem.lean#L60) · [`calibrated_wave`](theory/Gpt/GravityAuditOriginObserved.lean) |
| [Affine origins II](projects/optics/pairs.md) | With no conjugate points and common kernel dimension below rank k, the positive and nonnegative loci are exactly the pairs A ⊆ B with A Fσ and B Fσδ covered by countably many closed null sets. A uniform negative margin is possible exactly when B is also Fσ. | L · [`origin_pair_classification`](theory/Gpt/GravityOriginPairTheorem.lean#L126) · [`margin_classification`](theory/Gpt/GravityPairMargin.lean#L19) |
| [Timelike sampling](projects/energy/boosts.md) | Two sharp square-root thresholds govern transfer from timelike samples to null averages. | L · [`classification`](theory/Gpt/GrailQTheorem.lean#L94) |
| [Short optical windows](projects/optics/windows.md) | Short-window shear and exact joint feasibility. Under [Theorem 7](projects/optics/windows.md#71-the-sharp-test-size), for A ≥ 3 minimum lengths and 0 < η < 1, the least witness size is the largest odd integer ≤ ⌈A⌉ + 2. At η = 0 or 1 it is two. | L · [`exact_iff`](theory/Gpt/RootMarkCriterion.lean#L78) · [`exact_witness_size`](theory/Gpt/RootParityExact.lean#L26) |
| [Conserved shells](projects/energy/shells.md) | Sharp shell growth costs and recovery from six velocities, or five in the trace-free class. | L · [`classification`](theory/Gpt/GravityAuditPulseFar.lean#L266) |
| [Array design](projects/plane-waves/arrays.md) | Five suitably placed lines distinguish plane waves with critical error powers seven and five. | L · [`power_classification`](theory/Gpt/GravityLaunchSeparation.lean#L621) |
| [Decay and moment thresholds](projects/energy/decay.md) | Sharp decay thresholds determine the guaranteed vanishing range of energy moments. | L · [`classification`](theory/Gpt/GrailQGradedTheorem.lean#L32) |

## Verification

**L** denotes a Lean theorem in the stated mathematical model. [Reproduction steps and proof map](VERIFICATION.md) give the pinned toolchain, exact assumptions, dependency chain and kernel checks. The order theorem uses infinite, exact records. [Companion proofs](theory/README.md) use a separate Lean build with the same toolchain and library snapshot.

## Authorship and review

Project direction and publication decisions belong to [zh3nggg](https://github.com/zh3nggg). OpenAI's Codex agents developed the proofs, the Lean formalisation, the expository text and the independent computational checks. Separate AI-assisted review covered scope, possible counterexamples and relevant prior work. This work has not undergone external peer review.

Corrections, overlooked references and improvements are welcome. See the [correction policy](CORRECTIONS.md) and [references in the order paper](projects/plane-waves/order.md#7-scope-and-prior-results).

Code is licensed under [Apache 2.0](LICENSE-CODE). Text and figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [scope and attribution](LICENSE).
