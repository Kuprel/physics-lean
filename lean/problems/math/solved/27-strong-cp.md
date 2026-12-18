# A three-family model with a dynamical phase

[`StrongCPExample.dynamic_model`](../../../checks/CheckStrongCP.lean)
uses two nonsingular mass matrices with simple singular spectra.
Their left bases give the mixing matrix from the
[three-family construction](20-families.md). Its $(0,1,0,1)$ quartet has
imaginary part $-2/27$.

Let $\phi=\arg\det(M_u M_d)$. For each bare angle $\theta$, give a phase
$a$ and its conjugate momentum $p$ the Hamiltonian
$$H_\theta(a,p)=\tfrac12p^2+1-\cos(\theta+\phi+a).$$
The two terms are nonnegative and the state $(-\theta-\phi,0)$ has
energy zero. All global minima have $p=0$ and
$\theta+\phi+a=2\pi k$ for an integer $k$. Both the Hamiltonian and its
vector field are periodic under $a\mapsto a+2\pi$.

The [Hamilton equations](../../../math/ThetaRotor.lean) are
$\dot a=p$ and $\dot p=-\sin(\theta+\phi+a)$. The vector field is
1-Lipschitz in the maximum norm. The [global flow proof](../../../math/AutonomousFlow.lean)
uses a uniform time step, glues trajectories in both directions and
proves uniqueness on overlaps. Energy is conserved, each minimum is a
stationary trajectory and nonzero initial momentum moves the phase.

This is the model-existence claim in the [mathematical target](../UnsolvedTargets.lean).
The potential is specified in the construction. Deriving it from QCD
and predicting an experimental dipole moment are outside that claim.

To check the combined model from `lean/`, run
```sh
lake build math.ThetaRotor math.FamilyQuartets problems.math.UnsolvedTargets
lake env lean checks/CheckStrongCP.lean
```
