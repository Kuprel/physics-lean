import FromAxioms.Reversible
import FromAxioms.Averaging
import FromAxioms.Ball
import FromAxioms.BallFromSymmetry
import FromAxioms.Counting
import FromAxioms.Composite
import FromAxioms.Qubit
import FromAxioms.Continuity
import FromAxioms.Capacity
import FromAxioms.Bell
import FromAxioms.Locc
import FromAxioms.Relativity
import FromAxioms.Spin
import FromAxioms.Exchange
import FromAxioms.Forces
import FromAxioms.HigherSpin
import FromAxioms.Gauge
import FromAxioms.Charges
import FromAxioms.Scales
import FromAxioms.Uncertainty
import FromAxioms.Edge
import FromAxioms.Horizon
import FromAxioms.BitAxioms
import FromAxioms.ThreeDimensions
import FromAxioms.Universal
import FromAxioms.Wigner
import FromAxioms.SpinStatistics
import FromAxioms.Soft
import FromAxioms.Raychaudhuri
import FromAxioms.Unruh
import FromAxioms.Curvature
import FromAxioms.Maxwell

/-!
# From axioms

Machine-checked companions to the page "Quantum theory from five axioms".
Each file follows one step of the page.

| Step | File | What it checks |
|------|------|----------------|
| 1 | `Reversible` | a classical bit cannot flip smoothly, a ball can |
| 2 | `Averaging`, `Ball`, `BallFromSymmetry`, `BitAxioms` | the bit is a ball |
| 3 | `Counting`, `Composite`, `ThreeDimensions` | the count `K(N) = N ^ r`, three dimensions |
| 4 | `Qubit`, `Continuity`, `Capacity` | the ball is a qubit, and the Schrödinger equation |
| 5 | `Bell`, `Capacity`, `Composite`, `Locc`, `Universal` | entanglement, CHSH, no signalling |
| 6 | `Relativity` | one free constant, and a top speed |
| 7 | `Spin`, `Wigner` | mass and spin, and a particle built from them |
| 8 | `Exchange`, `SpinStatistics` | the exchange sign, Pauli's exclusion, spin and statistics |
| 9 | `Forces`, `HigherSpin`, `Gauge`, `Soft` | the menu of forces |
| 9, the edge | `Curvature` | curvature, the Bianchi identities, Einstein's tensor |
| 9 | `Maxwell` | Maxwell's equations in curved spacetime, with no approximation |
| 10 | `Charges` | the electric charges |
| 11 | `Scales` | Planck units and black hole entropy |
| The edge | `Uncertainty`, `Edge`, `Horizon`, `Raychaudhuri`, `Unruh` | horizons, Jacobson |

Every theorem here is an if-then statement. The assumptions are written in the theorem.
The file `Audit.lean` lists the logical axioms the proofs rest on.
-/
