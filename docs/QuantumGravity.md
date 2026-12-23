# Quantum matter and gravity

**Start with quantum rules alone and derive how spacetime bends and how
that bending changes the next quantum measurement.**

[Stage 8](../refactor-plan.md#quantum-matter-and-gravity) is open. The first
target is a model in which changing a quantum preparation makes a
measurable difference to the gravitational field and to a later
detector probability. The calculation should predict the odds of an
outcome. A single click can still be random.

## What counts as a derivation?

Specify the microscopic states, dynamics, observables, preparations and
measurement protocol. These are mathematical definitions and physical
model choices. Use only Lean's three standard axioms for the proofs.
Leave the bulk metric, its response to matter and the detector's
response to that metric out of the inputs. Check whether any of these
have been encoded indirectly in the quantum interactions.

| Step | What to establish | What would leave a gap |
|---|---|---|
| 1. Change the matter | Prepare two states of the same quantum system. Hold the probe, calibration and readout fixed. | Fitting a new interaction for each state. |
| 2. Recover geometry | Reconstruct distances, causal propagation and a clock scale from quantum observables. Describe any ambiguity left by the data. | Selecting a gravitational solution in advance. |
| 3. Derive bending | Show that changing the state changes a tidal measurement, such as the relative acceleration of neighboring freely falling probes. Derive the field equation, its coupling and the regime where it holds. | A coordinate change, or imposing Einstein's equation as a hypothesis. |
| 4. Predict another measurement | Propagate a probe through the reconstructed geometry. Predict the probability of a specified outcome at a setting excluded from steps 2 and 3. | Reading that probability back from the reconstruction data. |
| 5. Check independently | Evolve the original quantum system and compute the Born probability for the same outcome. Bound the difference between the two calculations. | Adjusting the detector after seeing the answer. |

## A test that can fail

For example, split a probe into two paths and recombine it. A change
in the gravitational field may change the relative phase and hence
the chance of finding the probe at one output. Fix the paths and the
readout before computing the answer. Show why the geometry determines
the phase and the normalization. Include a control that removes the
bending while preserving the rest of the protocol.

For preparations $i=0,1$, let $p_i$ be the direct quantum probability
and $q_i$ the prediction using geometry. A useful first theorem would
prove, for specified errors $\varepsilon_i$,

$$
|p_i-q_i|\le\varepsilon_i,\qquad
|q_1-q_0|>\varepsilon_0+\varepsilon_1.
$$

The quantum probabilities must then differ in the predicted direction.
The bounds should include approximations used to extract the geometry
and propagate the probe. Identify where a single classical geometry
fails, for example when the probe becomes entangled with the source.

## What is already available?

The [circle model](ThermalCircle.md) obtains a stress profile from a
quantum state. A chosen frame evolution relates it to a bulk geometry.
The [charged spherical model](BlackHole.md#how-much-geometry-comes-from-the-quantum-dynamics)
adds a sphere and a rule for reducing a circle. The
[clock calculation](ClockEntropy.md) predicts a fourth probability
from three readings in that family. The missing step is to derive the
geometry and the response of the detector from the same microscopic
quantum dynamics.

[Full AdS/CFT](U23Roadmap.md) asks for a correspondence between two
specific physical theories. One successful measurement in a reduced
model would test a mechanism. A general derivation must explain why
different probes see the same geometry, specify the quantum corrections
and establish the domain of validity. Applying it to our universe
would require separate observational evidence.
