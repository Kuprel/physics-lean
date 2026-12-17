# What a thermal packet model proves about evaporation

The [open question](EvaporationProblem.md) asks what the dynamics of gravitational
collapse actually do. The construction below solves the earlier finite
encoding problem. A second channel gives identical local observations and
destroys phase information. The [endpoint tests](EvaporationEndpoint.md)
apply to a physical map once it has been derived.

The [Lean theorem](FromAxioms/ShellEvaporation.lean) gives a stronger finite
bound than the limit in [the target](UnsolvedTargets.lean). For any
input dimension $d\ge2$, any $n\ge1$, any density matrix $\rho$, and any
set $J$ of positions with $2|J|<n$, the output isometry $V$ satisfies

$$
 V^\dagger V=I_d,\qquad
 \operatorname{Tr}_{J^c}(V\rho V^\dagger)=\bigotimes_{i\in J}\gamma_i .
$$

The model has no boundary system. It chooses the packet spectrum and the
initial mass for each run. The energy-conserving construction uses one
positive energy with $q$ distinguishable labels at each step, and $q$ grows
with the run length. The temperature fixes the weights by the Gibbs rule.
Since the labels have equal energy, those weights are uniform at every
positive temperature. This proves compatibility of the conditions in the
finite model. A physical collapse calculation would have to derive the
packet spectrum and the emission dynamics.

## Encoding and tracing out packets

Three packets already show the effect. With arithmetic modulo five,

$$
 V|a\rangle=\frac{1}{\sqrt5}\sum_{u=0}^4
     |a+u,\ a+2u,\ a+3u\rangle,\qquad a\in\{0,1\}.
$$

Each coordinate takes all five values once. Any two coordinates determine
both $a$ and $u$, so tracing out those two kills the cross terms. The
remaining packet has state $I_5/5$ for every input, even a superposition.

Use a version of the [quantum polynomial code of Cleve, Gottesman and Lo,
Theorem 5](https://arxiv.org/pdf/quant-ph/9901025). Put
$m=\lfloor(n-1)/2\rfloor$. Choose a prime $q\ge\max(d,n+2)$, distinct
nonzero nodes $x_1,\ldots,x_n$ in $\mathbb F_q$, and distinct field labels
$a$ for the input basis. For each polynomial $u$ of degree less than $m$,
set $P_{a,u}(X)=a+Xu(X)$. At $m=0$ only the zero polynomial is used.
Encode coherently by

$$
 V|a\rangle = q^{-m/2}\sum_u
 |P_{a,u}(x_1),\ldots,P_{a,u}(x_n)\rangle .
$$

All words are distinct because more than $m$ evaluations determine a
polynomial of degree at most $m$. Evaluating it at zero gives $a$, and
the rest of its coefficients give $u$. Thus the columns are orthonormal.

Let $|J|=k\le m$. The complement has at least $m+1$ nodes. In the
partial trace a term indexed by $(a,u)$ and $(b,v)$ survives only if the
words agree there. Hence $a=b$ and $u=v$. This deals with all input
coherences. For a fixed $a$, the evaluations on $J$ are uniform. Indeed,
given any shift $z\in\mathbb F_q^J$, interpolate a polynomial $w$ of
degree less than $m$ taking values $z_i/x_i$ at the observed nodes.
The bijection $u\mapsto u+w$ adds exactly $z$ to the observed word.
For the empty set use $w=0$. Every observed word therefore has weight
$q^{-k}$. Summing against $\rho_{aa}$ gives $I_{q^k}/q^k$ since
$\operatorname{Tr}\rho=1$.

Lean checks [interpolation](FromAxioms/PacketPolynomial.lean) and the
[partial trace of the actual encoded state](FromAxioms/PacketCode.lean).
The adjoint recovers the input on the image. The output of a unit vector
is a unit vector, whose projector has spectrum contained in $\{0,1\}$.
Its [von Neumann entropy](FromAxioms/RadiationState.lean) is zero.

## Sequential dynamics and the area allowance

Set $c=k_B=1$ and fix any $G,\hbar>0$. With $r$ packets left take

$$
 M_r=\sqrt{\frac{\hbar r\log q}{4\pi G}},\qquad
 E_r=M_r-M_{r-1},\qquad T_r=\frac{\hbar}{8\pi G M_r}\quad(r\ge1).
$$

The first isometry is $V$ with its output split into the first packet
and the remaining word. Each subsequent isometry splits the first letter
from that word, leaving every emitted packet untouched. The empty word
spans the final interior and $M_0=0$. No temperature at zero mass is needed.

The [step rule](FromAxioms/PacketEmission.lean) conserves energy on every
amplitude because $M_r=E_r+M_{r-1}$. In particular $\sum_r E_r=M_n$.
For $A_r=16\pi G^2M_r^2$, the entire remaining word space has dimension
$q^r=\exp(A_r/(4G\hbar))$. The initial input fits since $d\le q^n$.
At step $r$, the packet Hamiltonian is $E_r I_q$, so
$\gamma_r=\exp(-E_r I_q/T_r)/\operatorname{Tr}\exp(-E_r I_q/T_r)=I_q/q$.
The trace distance of every tested marginal is exactly zero for $n>2k$.
The supremum over the inputs and the packet sets is therefore eventually
zero for every fixed $k$.

## Unequal energies

The separate theorem `ShellEvaporation.thermal` allows arbitrary finite
level energies and temperatures. It adds $q$ labels at each level and
encodes the pair $(a,t)$, where $t$ is a whole string of energy levels,
as the constant coefficient. Choose $q$ large enough for all such pairs.
Weight the superposition over $t$ by the square root of its product Gibbs
probability and include $t_i$ in packet $i$. The lost shares determine
$(a,t,u)$, so the same partial trace leaves the product Gibbs distribution
on the observed levels and uniform independent labels. The
[product formula](FromAxioms/PacketGibbs.lean) is exact. This multilevel
extension imposes no conservation law. With sharp mass before and after a
step, conservation confines the emitted packet to their energy difference.

## Why the small packets cannot decide the issue

Compare two maps on the same inputs and the same outgoing packets,

$$
 \Phi(\rho)=V\rho V^\dagger,\qquad
 \Psi(\rho)=V\Delta(\rho)V^\dagger,\qquad
 \Delta(\rho)=\sum_a |a\rangle\langle a|\rho|a\rangle\langle a|.
$$

The second map measures the input label and discards the result. Since
$\Delta$ preserves trace, the marginal formula gives exactly the same
answer for both maps on every set with $2|J|<n$. Yet $\Psi$ maps the two
orthogonal states $(|0\rangle\pm|1\rangle)/\sqrt 2$ to the same mixture.
No isometry can do that. In fact, for either basis input the two maps agree
on the entire radiation and hence on the entropy of every initial segment.
Even the complete entropy history for such an input misses the lost phases.
[Lean checks](CheckShellEvaporation.lean) the local equality and the
obstruction on the off-diagonal matrix unit $|0\rangle\langle1|$.

## Running the checks

From the repository root run `bash lean/check-evaporation.sh`.
[Build and audit details](EvaporationProblem.md#running-the-checks)

[The check](CheckShellEvaporation.lean) instantiates the unchanged
`UnsolvedTargets.evaporation` with the terminal word dimension and the two
suprema computed from the same encoder. It also checks the comparison with
dephasing and prints the logical axioms used by the results.
