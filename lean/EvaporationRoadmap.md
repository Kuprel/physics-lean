# Black-hole evaporation unitarity

**Paused on 17 December 2026. The physics problem remains open.**

The [question in todo.txt](../todo.txt#L490) asks whether a single microscopic
theory recovers the full quantum state in the original asymptotic region.
[EvaporationProblem.md](EvaporationProblem.md) spells out the proposed
specialization to a massless scalar and gravitational radiation. Parts of
that document describe the intended interface ahead of the build.

## Where the work stands

| Work | Status at the pause |
| --- | --- |
| Stronger task wording and generated task catalogue | Saved. All 70 map tests passed before changing the public Lean target. |
| Physical comparisons, regulated measurements and recovery criteria | Lake built [EvaporationProblem](FromAxioms/EvaporationProblem.lean). These results are conditional on evidence for a model. |
| Source calibration, energy accounting, local object tests and the [proposed statement](FromAxioms/EvaporationStatement.lean) | Written. Some individual proofs passed an interactive Lean check. The full build and axiom audit are pending. |
| Recovery from fresh trials | The first version passed interactive checks with convergence of the full radiation kernel assumed. Removing that assumption is in progress. |
| Microscopic example | No model has been shown to pass all the tests. Neither physical verdict has been proved. |

## Resume in this order

1. **Complete the instrument checks.** Finish the builds of
   `EvaporationQuestion` and `EvaporationSource`. Check the `Alarm` proof,
   merge it into [EvaporationApparatus](FromAxioms/EvaporationApparatus.lean)
   and check `EvaporationStatement`. An alarm should be witnessed by a single
   bounded-region measurement whose late signal exceeds its calibration
   error by a fixed margin.
2. **Check the proposed counterexample to the weaker polynomial test.**
   Build `EvaporationSpectator`. Verify the change of scalar probes and the
   link to the doubled experiment before checking visibility, exclusion
   and the counterexample. Merge into `EvaporationReadability.lean`.
   The idea is to put an extra two-state label in off-diagonal metric
   readings. Incident polynomials can detect the label while the outgoing
   channel loses its relative phase. Show explicitly why both metric
   symmetry and independent scalar calibration exclude this construction.
   The argument starts from a qualifying model of the weaker class and
   supplies no such starting model.
3. **Reduce the convergence requirement to one column.** Choose one
   prepared trial and one radiation basis mode with positive limiting
   probability. Require convergence of the interference measurements
   against that mode on fresh trials and saturation of their squared
   norms in finite windows. Retain the physical tests, finite-time
   convergence, energy control and zero limiting mass and object signal
   on the chosen trial.
   - Use boundedness to obtain a limiting kernel along each ultrafilter
     refining the prescribed cutoff-first limit.
   - Prove that the measured column fixes the same output vectors,
     including their relative phases, on every refinement. Use the
     generator calculation to extend this to time-translated trials.
   - Use density to identify a single isometry on the whole input space.
     Prove that all limiting kernels agree and deduce ordinary convergence,
     trace retention and recovery. Check the converse as well.
   - Update [the public checks](CheckEvaporationProblem.lean), especially
     `one_column`. Inspect its hypotheses to make sure full late kernel
     convergence has actually been removed.
4. **Connect the checked targets.** Once the imports build, expose
   `evaporationFromCollapse`, `evaporationCounterexample`,
   `evaporationRealizable`, `evaporationForced` and `evaporationCountermodel`
   in [UnsolvedTargets.lean](UnsolvedTargets.lean). Keep
   `evaporationScattering` available for the endpoint checks. Point
   [the map](../map/research.js) at `evaporationFromCollapse`, regenerate
   the catalogue and synchronize the documentation.
5. **Verify from the repository root.** Run all three commands below.
   Resolve errors and warnings, inspect the axiom audit and check the
   documentation links before recording a complete formalization.

   ```sh
   bash lean/check-evaporation.sh --batch
   bash lean/check-evaporation.sh
   node --test --test-concurrency=1 map/tools/*.test.js
   ```

The local checkpoint is in `lean/.lake/evaporation/fullcheck/`. It includes
the build logs, staged proofs, merger notes in `progress_current.md` and
the proposed target block in `targetFinal.txt`. The staged proof order is
`GenBase → GenOrbit → GenMoving` for the anchor,
`GenFresh → GenAlong → Compact → GenRecover → GenCriterion` for fresh trials
and `GenInt → GenData → GenFixed → GenPositive` for interference.
The earlier versions are in `v1/`. Preserve the local archive
`lean/.lake/evaporation/drafts-at-pause-20261217.tgz` before clearing Lake's
cache. These draft files are outside version control.

## Remaining physical work

The central missing step is to specify independent microscopic dynamics
and prove the collapse, low-energy gravity, Hawking radiation and limit
obligations for that same model. A useful intermediate result would derive
strictly positive transmission from the radial wave equations, removing
one assumption about the reference power. This would still leave the
existence and convergence of the reference spectrum to establish.

A positive verdict requires a single time-translation-intertwining isometry,
preservation of entanglement with every finite reference and zero remnant
probability. A negative verdict needs a model meeting the same physical
tests and a demonstrated failure of recovery. The universal claim also
requires a proof that the qualifying class is inhabited.
