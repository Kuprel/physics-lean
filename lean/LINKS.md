# Map link proofs

Snapshot [f52fd1b](https://github.com/Kuprel/physics-lean/commit/f52fd1b) has 328 links. There are 195 proofs and 74 premise links. The table ranks the 18 cited and 41 open links by estimated difficulty, with ties by destination. A cited link can connect a cited source to an existing theorem that already takes the source equation as a hypothesis.

The result column describes proofs on this branch. A conditional result proves the stated implication under the listed hypotheses. A partial result proves a narrower claim. Neither label changes the shared map. The main worktree owns its imports and generated files.

| Rank | Source | Destination | Map | Result on this branch |
|---:|---|---|---|---|
| 1 | `anomalies` | `charges` | cited | Proved implication. [AnomalyTraces.family_cancel](FromAxioms/AnomalyTraces.lean) shows that cancellation of the cubic and linear generator traces for the listed family is equivalent to the up charge 2/3 and electron charge −1. |
| 2 | `einstein` | `lorentz-force` | cited | Proved implication. [EinsteinForce.from_action](FromAxioms/EinsteinForce.lean) derives the field equation, then the force on matter for a Maxwell potential and nonzero coupling. |
| 3 | `einstein` | `black-hole-radius` | cited | In the radial ingoing ansatz, [GravityActionLinks.radius_from_action](FromAxioms/GravityActionLinks.lean) constructs the volume factor, derives the vacuum equation and uses [SphericalVacuum](FromAxioms/SphericalVacuum.lean) to force the horizon radius. |
| 4 | `einstein` | `entropy-bound` | cited | Proved implication. [EinsteinSheet.integrated](FromAxioms/EinsteinSheet.lean) derives the field equation and beam source law, then integrates with variable cutoffs. The chart, optical evolution, entropy conditions and integrability are inputs. |
| 5 | `formula` | `planck` | cited | Conditional. [PlanckResponse.gravity_collider](FromAxioms/PlanckResponse.lean) proves a relative error of at most 1.31 × 10⁻³⁰ at or below 13600 GeV. The linear correction model and its Planck-scale operator bound remain physical inputs. |
| 6 | `first-order` | `einstein` | cited | Conditional. [GravityActionLinks.weak_iff](FromAxioms/GravityActionLinks.lean) identifies the stationary equation on the first-order wave. [FirstOrderAction](FromAxioms/FirstOrderAction.lean) completes the free action. The initial action and prescription are inputs. |
| 6 | `curvature` | `einstein` | cited | Conditional. [PalatiniVariation.equation](FromAxioms/PalatiniVariation.lean) proves equivalence of local stationarity and the full field equation for a metric connection with volume density. The density variation and matter coupling are specified. General Lovelock classification is separate. |
| 7 | `charge` | `anomalies` | cited | Part. [AnomalyTraces.polynomial](FromAxioms/AnomalyTraces.lean) extracts all four coefficients from diagonal gauge and gravitational traces. The quantum anomaly theorem is still cited. |
| 7 | `symmetry-group` | `anomalies` | cited | Part. [AnomalyTraces.polynomial](FromAxioms/AnomalyTraces.lean) extracts all four coefficients from diagonal gauge and gravitational traces. The quantum anomaly theorem is still cited. |
| 7 | `equivalence` | `anomalies` | cited | Part. [AnomalyTraces.polynomial](FromAxioms/AnomalyTraces.lean) extracts all four coefficients from diagonal gauge and gravitational traces. The quantum anomaly theorem is still cited. |
| 8 | `charges` | `formula` | cited | Part. [HiggsTerms.yukawa](FromAxioms/HiggsTerms.lean) classifies all three neutral single-doublet Yukawa couplings for the listed family and rules out bare left-right masses. |
| 8 | `symmetry-group` | `formula` | cited | Part. [HiggsTerms.potential](FromAxioms/HiggsTerms.lean) derives the invariant scalar potential from SU(2) symmetry and a polynomial of degree at most four on one real axis. |
| 8 | `maxwell-curved` | `formula` | cited | Part. [MaxwellAction](FromAxioms/MaxwellAction.lean) proves the local variational equation, gauge invariance, stress and both quadratic remainders of the Abelian term. |
| 8 | `einstein` | `formula` | cited | Part. [FirstOrderAction.metric_action](FromAxioms/FirstOrderAction.lean) recovers the scalar curvature density. [PalatiniVariation](FromAxioms/PalatiniVariation.lean) computes the boundary term and field equation. |
| 8 | `every-spin` | `formula` | cited | No new proof here yet. |
| 8 | `all-particles` | `formula` | cited | No new proof here yet. |
| 8 | `qed` | `formula` | cited | No new proof here yet. |
| 9 | `spin-statistics` | `every-spin` | cited | Conditional. [SpinContinuation](FromAxioms/SpinContinuation.lean) derives the sign at arbitrary spin from analyticity, boost covariance, locality and spectral positivity. A separate free-field theorem gives the exchange law on creation pairs. |
| 10 | `quantum-theory` | `measurement` | open | Open research question. |
| 10 | `same-odds` | `measurement` | open | Open research question. |
| 11 | `black-hole-temperature` | `information-paradox` | open | Open research question. |
| 11 | `quarter-area` | `information-paradox` | open | Open research question. |
| 11 | `schrodinger` | `information-paradox` | open | Open research question. |
| 12 | `free-field` | `vacuum-energy` | open | Open research question. |
| 12 | `einstein` | `vacuum-energy` | open | Open research question. |
| 13 | `given-cast` | `why-this-cast` | open | Open research question. |
| 13 | `formula` | `why-this-cast` | open | Open research question. |
| 13 | `alpha` | `why-this-cast` | open | Open research question. |
| 14 | `einstein` | `causal-order` | open | Open research question. |
| 15 | `saturation` | `planck-scale-physics` | open | Open research question. |
| 15 | `bits` | `planck-scale-physics` | open | Open research question. |
| 15 | `smallest-length` | `planck-scale-physics` | open | Open research question. |
| 15 | `quarter-area` | `planck-scale-physics` | open | Open research question. |
| 15 | `jacobson` | `planck-scale-physics` | open | Open research question. |
| 15 | `planck` | `planck-scale-physics` | open | Open research question. |
| 15 | `holographic-theory` | `planck-scale-physics` | open | Open research question. |
| 16 | `entropy-bound` | `holographic-theory` | open | Open research question. |
| 16 | `boundary-stress` | `holographic-theory` | open | Open research question. |
| 16 | `central-charge` | `holographic-theory` | open | Open research question. |
| 16 | `ads-killing` | `holographic-theory` | open | Open research question. |
| 16 | `ads-scalar` | `holographic-theory` | open | Open research question. |
| 16 | `area-entanglement` | `holographic-theory` | open | Open research question. |
| 16 | `cardy` | `holographic-theory` | open | Open research question. |
| 16 | `hawking-page` | `holographic-theory` | open | Open research question. |
| 17 | `qed` | `interacting-fields` | open | Open research question. |
| 17 | `free-field` | `interacting-fields` | open | Open research question. |
| 18 | `holographic-theory` | `our-universe` | open | Open research question. |
| 18 | `H` | `our-universe` | open | Open research question. |
| 18 | `bits` | `our-universe` | open | Open research question. |
| 19 | `formula` | `dark-sector` | open | Open research question. |
| 20 | `why-this-cast` | `theory-of-everything` | open | Open research question. |
| 20 | `planck-scale-physics` | `theory-of-everything` | open | Open research question. |
| 20 | `interacting-fields` | `theory-of-everything` | open | Open research question. |
| 20 | `information-paradox` | `theory-of-everything` | open | Open research question. |
| 20 | `our-universe` | `theory-of-everything` | open | Open research question. |
| 20 | `vacuum-energy` | `theory-of-everything` | open | Open research question. |
| 20 | `dark-sector` | `theory-of-everything` | open | Open research question. |
| 20 | `measurement` | `theory-of-everything` | open | Open research question. |
| 20 | `causal-order` | `theory-of-everything` | open | Open research question. |
