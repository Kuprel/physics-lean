# Proof and map audit · 15 December 2026

The installed library built successfully. [Audit.lean](Audit.lean) checked 8,228
theorem declarations across 197 modules, including private and generated proofs.
No project axiom was declared. The only logical axioms used were `propext`,
`Classical.choice` and `Quot.sound`. The public source index counts 4,628
named theorems and lemmas. Lean's larger count includes generated declarations.

A Lean proof establishes a conditional statement. It can be correct even when a
description silently drops a hypothesis or the hypotheses exclude the physical
example. The review compared the disputed statements, witnesses and counterexamples
with the [map](../index.html), [essay](../info/index.html) and earlier audit lists.
The tables distinguish new proof work from corrections to the stated scope.
The [physics queue](../TODO) retains stronger results that still need a proof.

## Findings and resolutions

| Area | Finding | Resolution and limits |
| --- | --- | --- |
| Finite reconstruction | The final family could refer to different tests or normalized states from the original labs. | [Reconstruction](FromAxioms/Reconstruction.lean) defines the observed family from the original cone, total and tests. `same_experiments` checks the identification. `quantum_theory` gives states, reversible gates and effects together at every positive finite size. [QuantumConsequences](FromAxioms/QuantumConsequences.lean) uses the operational reconstruction. |
| Laboratory assumptions | Independent inputs, conditional preparations and a condition on all candidate states could be conflated. | [Postselection](FromAxioms/Postselection.lean) distinguishes keeping an actual outcome from testing arbitrary candidates. [JointProducts](FromAxioms/JointProducts.lean) derives exact product preparations. The setting includes independent controls, retaining outcomes on either side and running devices beside an idle system. The register argument needs these operational rules. |
| A1–A5 and spheres | Counting alone does not give the full subspace rule. A number between zero and one need not correspond to an available test. Older comments still called the sphere result open. | The map identifies the finite shape, tomography, operational face rules, pure-state paths and availability of tests separately. [Laboratory.positive](FromAxioms/Laboratory.lean) applies A5 to the joint readings. [SphereRecovery](FromAxioms/SphereRecovery.lean) supplies the pole rotations in the required odd dimensions. The qubit and device examples cover their respective hypotheses. A single example satisfying every new register and face hypothesis together has not been established here. |
| Dynamics and gates | A4 does not imply regularity in elapsed time. A generating Lie algebra and an exact gate sequence are different results. | The time law and continuity are separated. [Evolution](FromAxioms/Evolution.lean) states the matrix representative needed for projective evolution. The map distinguishes general generator results, exact gate constructions, and the specific z-axis calculation in [Qubit](FromAxioms/Qubit.lean). |
| Measurement and entanglement | State update, a chosen basis and locality were easy to infer from probability statements alone. | The record model, projective faces, singlet bounds, local channels and unconditioned marginal probabilities are stated with their domains. Commutation on separate factors does not prove relativistic microcausality for fields. |
| Frames and particles | The order, clock calibration and possible boosts require precise hypotheses. The old one-axis calculation inserted energy and momentum by definition. | [SignalAccess](FromAxioms/SignalAccess.lean) derives the timelike order from either of two protocols. [RodCalibration](FromAxioms/RodCalibration.lean) derives reciprocal clock rates with a common transverse length standard. [FreeAction](FromAxioms/FreeAction.lean) obtains the charges by endpoint variation of the free proper-time action. [ParticleFrames](FromAxioms/ParticleFrames.lean) proves covariance and reaches the whole positive massive shell from rest using the full group. Signal availability, the standard and the action are physical inputs. |
| Massless polarizations | The old group argument assumed differentiability, a helicity state and trivial action of the shifts. | [FiniteHelicity](FromAxioms/FiniteHelicity.lean) derives all three for finite norm-preserving actions with continuous turns. Irreducibility gives a single integer helicity without mirrors, and either one parity state or a pair of opposite helicities with mirrors. [HelicityCover](FromAxioms/HelicityCover.lean) classifies finite irreducible polarizations on the double cover of the proper little group. [SpinLittle](FromAxioms/SpinLittle.lean) identifies that group with the actual spinor stabilizer. [SpinParticle.light_classification](FromAxioms/SpinParticle.lean) transfers the classification. |
| Frame lifts | The light-ray cover alone did not cover spacetime motions. | [SpinPoincare](FromAxioms/SpinPoincare.lean) proves that the projection is a two-sheeted covering map of topological groups, including translations. [SpinAccess](FromAxioms/SpinAccess.lean) connects the two lifts to calibrated event readings after a possible reflection, and proves the Wigner rotation has the orientation of the original frame change. |
| Massive spin | The ordinary rotation action did not realize half-integer spin. | [SpinPower](FromAxioms/SpinPower.lean) builds the symmetric powers with their inherited norms. [SpinWeights](FromAxioms/SpinWeights.lean) uses rotations about two axes to prove irreducibility in the finite spin space. [SpinParticle](FromAxioms/SpinParticle.lean) recovers all n+1 states at rest for spin n/2. |
| Wavefunctions | A representation on functions can preserve a formal integral even if the integral diverges. | [SpinWave](FromAxioms/SpinWave.lean) and [LightMeasure](FromAxioms/LightMeasure.lean) prove the group law, integral preservation and both directions of the integrability criterion for the two families. The massless case excludes zero momentum. The choice of frames is set-theoretic. Measurability, strong continuity, irreducibility on the full Hilbert space and exhaustion remain to be proved. |
| Soft factors | Requiring invariance for every assignment of momenta can force all couplings to vanish. Equality for two species alone does not establish universality. | The map uses fixed collisions and their frame orbits, with nonzero examples. [PhysicalInputs.universal_on_connected_species](FromAxioms/PhysicalInputs.lean) propagates equality over a connected graph of deflecting collisions. A nonzero coupling, the spin and the soft factor are physical inputs. |
| Field equations and signs | The kinetic convention, derivative ansatz and force normalization were understated. The range calculation used a derivative formula without the derivative in its conclusion. | [GravitySign](FromAxioms/GravitySign.lean) bounds the shear kinetic energy and excludes the zero coefficient using a positive source. The sign also uses conservation and reciprocity. [PhysicalLinks](FromAxioms/PhysicalLinks.lean) proves the derivative statement and connects the static exchange to Maxwell's equation. The Yukawa exponential governs the field multiplied by distance. |
| Charge and QED | The neutrino example gave the wrong atomic prediction. The static exchange, spinor and magnetic-moment descriptions could imply more than the calculations. | [Charges](FromAxioms/Charges.lean) and the interactive example agree. At up-quark charge 1 and electron charge −2 with the extra neutrino, hydrogen is neutral and deuterium has charge +1. The map identifies the tree and one-photon inputs, normalization, and the limits of the anomaly and coupling calculations. The Dirac magnetic moment remains cited. |
| Quantum fields | Finite lattices, polynomial states, operator domains and continuum time evolution were mixed together. | The map now gives the model and domain for each result, including the shifted static sources. The exchange arrow uses `Links.creation_rule_sign`. Covariant interacting fields and an operator continuum limit require more work. |
| Gravity | The old plan treated Einstein's equation as one open item. | [HeatEquation.einstein_from_horizons](FromAxioms/HeatEquation.lean) gives a single cosmological constant on a smooth four-dimensional chart under the local heat and area law, the screen geometry and stress conservation. The [plan](drafts/plans/einstein.md) separates that theorem from the self-coupling and uniqueness problems. A proof of the area law cannot reuse a premise that already assumes it. |
| Thermal physics | Imaginary periodicity alone need not imply a general thermal state. Horizon time, surface gravity and factors of the speed of light needed an explicit link. | [PhysicalLinks](FromAxioms/PhysicalLinks.lean) includes the normalization at infinity and the temperature formula. The map separates the thermal reading, horizon correlator, finite Gibbs bath, KMS identities and geometric period calculation. |
| Area bounds and AdS | Information capacity needs a physical connection to area. A leading Cardy estimate or a restricted surface minimum could read as an unrestricted equality. | The two routes to H retain their crossing and capture conditions, including how the area enters. The map identifies the readout table, beam and slab examples, the allowed pairings, the metric ansatz and the counting input. [PhysicalInputs](FromAxioms/PhysicalInputs.lean) proves a finite-cutoff interval inequality and carries the counting error through the entropy comparison. |

## Map verification

| Check | Result |
| --- | --- |
| All 156 boxes | 113 machine-checked results, 16 assumptions, 6 citations, 11 open questions, 9 axioms and the setting. |
| All 305 arrows | 167 compiled proof paths and 74 matched premises. The remaining 23 touch cited results and 41 touch open questions. No unmatched premise or missing proof path between checked results. |
| Individual statements | The map lists 1,582 different declarations across all 197 modules. The per-theorem report covers 1,417 distinct theorems on checked boxes. A matched arrow proves a particular use. Other statements in the box can have different inputs. |
| Reconstruction | Every incoming arrow is checked against `Reconstruction.quantum_theory` itself. Its starting points are the setting and A1–A5 in the operational forms above. No S axiom is required. |
| Status | 69 of 113 results have a route without a separate assumption, citation, open question or unverified link. This counts boxes and arrows. Conditions inside theorem statements still apply. |
| Rendering | Section titles have reserved space and routes avoid every unrelated box. The overview omits 61 direct links with an alternate path. Selecting either endpoint restores its direct links. **All links** shows all 305. The same graph drives the status page. |

[Checking instructions](README.md) include the commands for the library, logical
audit, dependency index and per-theorem report. The historical findings were
reviewed by mathematical claim. Repository history did not reliably identify
which assistant wrote a given proof.

## Simplifications

The reconstruction now shares the original lab data. The universality argument
uses connectedness instead of demanding a collision between every pair of species.
The map and audit share the same dependency checks. Two further opportunities
are a common example beam for `AreaCapacity` and `Bekenstein` and a shared
finite-mode setup for the lattice Fock calculations. These are maintenance
opportunities and do not change the stated results.
