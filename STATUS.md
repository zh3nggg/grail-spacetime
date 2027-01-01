# Scope of the proofs

The order paper is public in [GRAIL v0.1.0](https://github.com/zh3nggg/grail-spacetime/releases/tag/v0.1.0). Version 0.2.0 adds eight companion papers. Version 0.2.1 formalises the fixed-span bounds. Version 0.2.2 determines the least witness size, including both endpoint tolerances. Version 0.3.0 adds the classification of affine origins. Version 0.4.0 classifies positive and nonnegative loci jointly. The project is directed by [zh3nggg](https://github.com/zh3nggg). GPT agents contributed to the mathematics, formalisation, writing, literature checks and review. Separate proof checks do not constitute human peer review. [Version history](HISTORY.md) records the source revisions. No claim of exclusive priority is made.

**L** refers to checked Lean implications with their stated assumptions. Each paper gives a mathematical model. Observational feasibility, estimates under noisy measurement, physical realisability and all extensions beyond explicit statements require their own evidence.

| Work | Proof boundary |
| --- | --- |
| [Order reconstruction](projects/plane-waves/order.md) | The transverse scale and standard array are given. The data include all events on each sheet and all pairwise binary comparisons. Arbitrary spanning sets occur only in the fixed-background separation result. |
| [Tapering tubes](projects/energy/tubes.md) | The Einstein source obeys one of two stipulated timelike sampling bounds. Only the closed support of the sampler must fit inside the tube. No quantum state is inferred. |
| [Optical dissipation](projects/optics/sampling.md) | Continuous nonzero symmetric tidal fields. A local bound on the negative trace changes the covering criterion. |
| [Tidal eigenvalues](projects/optics/ranks.md) | Rank counts multiplicity in decreasing order. The weak threshold retains the common-kernel condition. |
| [Affine origins](projects/optics/origins.md) | Strict positivity of a sampled lower limit. The realising plane waves violate the null energy condition on an open slab. A nonnegative threshold has different exceptional sets. |
| [Affine origins II](projects/optics/pairs.md) | Both tests use the same rank k and the same record. The common kernel has dimension below k. Only the strictly positive set has prescribed convergence. The realisations violate the null energy condition. |
| [Timelike sampling](projects/energy/boosts.md) | Variation along the other null coordinate. Classical conserved tensors subject to numerical sampling inequalities. |
| [Short optical windows](projects/optics/windows.md) | Vacuum plane waves with a common vertex per list. The exact witness number assumes all long windows, interior marks, at least three minimum lengths of span and the stated intensity bound. Distinct marks can be arbitrarily close. |
| [Conserved shells](projects/energy/shells.md) | Fixed-thickness shells in the stated class. Recovery uses unbounded orders with prescribed shifts and all parallel lines for each velocity. |
| [Array design](projects/plane-waves/arrays.md) | Dense emission phases and protocol-dependent matching. Critical errors allow ambiguity. |
| [Decay and moment thresholds](projects/energy/decay.md) | Conserved Minkowski tensors. Support, velocity stability and the distinction between timelike and null lines matter. |

[Verification](VERIFICATION.md) · [Corrections](CORRECTIONS.md) · [Home](README.md)

Code is licensed under [Apache 2.0](LICENSE-CODE). Text and figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [scope and attribution](LICENSE).
