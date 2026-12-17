# Wilson mass gap

The continuum gap remains open. The results here use the public definitions of the [Wilson construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) and distinguish three estimates.

## Finite spatial slice

[WilsonReflection](../FromAxioms/WilsonReflection.lean) proves positivity of the reflection form from real and imaginary matrix entries. [WilsonFiniteGap](../FromAxioms/WilsonFiniteGap.lean) integrates the temporal Haar links. No nontrivial central phase is required.

For any nonnegative $\beta$, let $T$ be the resulting transfer operator, $E$ the set of spatial links and $\mu$ the probability law on a slice. The spatial Boltzmann factor can be included in $\mu$. Theorem `Colour.finite_gap` constructs a strictly positive eigenfunction $h$ with simple eigenvalue $r>0$. Every real continuous $f$ with $\int fh\,d\mu=0$ satisfies

$$
0\leq \int fTf\,d\mu\leq (1-e^{-2\beta |E|})\,r\int f^2\,d\mu.
$$

For inverse spacing $d$, the energy bound $-d\log(1-e^{-2\beta |E|})$ tends to zero on the running family. This is a limit of the bound alone.

## Volume-independent decay at strong coupling

[WilsonClustering](../FromAxioms/WilsonClustering.lean) proves exponential clustering for the normalized Wilson law on periodic four-dimensional lattices when $0\leq\beta\leq 1/1152$. Each link touches at most six plaquettes. Resampling one link at a time yields

$$
|\operatorname{Cov}(F,f)|\leq 8\,\|F\|_\infty\,\|f\|_\infty\,|S|\,2^{-k}.
$$

Here $F$ uses links based in layer zero, while $f$ uses a set $S$ of links based at periodic distance at least $k$ from that layer. Both observables are real and continuous. The estimate uses lattice steps. The [upstream running condition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L12-L14) makes $\beta$ eventually exceed this range uniformly in volume.

## Selected continuum phase

[WilsonSpectrum](../FromAxioms/WilsonSpectrum.lean) works with the joint spectral projections. Write $P_u$ for the projection onto energies in $(0,u]$ and define

$$
D_M = \{x : \|P_u x\|^2\leq M u^2\text{ for every }0<u\leq1\}.
$$

[CheckWilson](CheckWilson.lean) specializes the following statements to the public reconstruction.

* `test` proves that a gap exists exactly when some $D_M$ intersected with the field domain has closure containing an open ball. A ball of radius $\varepsilon$ gives a gap at least $\min(1,\varepsilon/(8(M+1)))$.
* `low_vectors` proves that in a gapless theory every $0<u\leq1$ admits a unit vector $v$ in that energy window with $|\langle v,x\rangle|^2\leq Mu^2$ simultaneously for all $M$ and all $x\in D_M$.
* `overlap_gap` gives a sufficient condition. For fixed $M$ and $c>0$, each unit vector in the range of $P_1$ must have squared overlap at least $c$ with some field vector in $D_M$.

The upstream [low-energy theorem](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/EveryPhase/Light.lean#L221-L232) allows a different constant for each finite sum of compactly supported field words. The uniform overlap condition is unproved.

## Verification

From the `lean` directory, with the upstream checkout at the revision linked above, run

```sh
bash yang-mills/check.sh /path/to/OpenAI-YM-20261028
```

The check compiles the upstream public interfaces with this project's Lean toolchain, verifies equality of the two Wilson probability laws, and checks the spectral statements using the public energy–momentum measure. The upstream existence proof is outside this build.
