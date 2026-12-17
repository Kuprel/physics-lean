# Vacuum shifts in a classical null dust model

Two questions remain open. [Predicting the cosmological constant](../todo.txt#L538)
requires deriving its sign and magnitude independently of the acceleration
data used for the [observational comparison](UnsolvedTargets.lean#L362).
The [full problem](../todo.txt#L550) also requires that the prediction
survive quantum corrections without retuning. Its [observable tests](UnsolvedTargets.lean#L373)
include the gravitational response of ordinary massive bodies. See
[Padilla's lectures](https://arxiv.org/abs/1502.05296) for the role of
radiative stability.

The [earlier benchmark](UnsolvedTargets.lean#L355) asks for one generally
covariant model.
[The proof](CheckVacuumEnergy.lean) works for every nonempty closed interval
$[a,b]$ with $a>0$, every $G>0$ and every mass $M>0$. It uses a
classical four-dimensional metric and a smooth spherical pulse of radiation.
Choose $\Lambda\in[a,b]$ once. In units with $c=1$, the two readings are

$$
 H=\sqrt{\Lambda/3}, \qquad
 K_{\rm pulse}-K_{\rm empty}=\frac{2GM}{r^3}
 \quad\text{outside the pulse}.
$$

Here $K$ is the sectional curvature of the angular two-plane at areal
radius $r$. Both preparations use the same gravitational parameters.
The result holds at every cutoff and after adding any constant to the
matter Lagrangian.

## The coupling that makes this work

Use a phase $\phi$, a density multiplier $\rho$, and a constant
$B=V(K_{\rm cut})+C$. The cutoff function $V$ is arbitrary and
$C$ is the extra shift. With signature $(-+++)$ take

$$
 X=g^{ab}\partial_a\phi\,\partial_b\phi,\qquad
 L_m=B-\tfrac12\rho X,\qquad
 T_{ab}=\rho\,\partial_a\phi\,\partial_b\phi+L_m g_{ab}.
$$

Variation of $\rho$ gives $X=0$. Varying the phase gives
$\nabla_a(\rho\nabla^a\phi)=0$ after integration by parts. The
multiplier permits a changing density along each null ray. For background
on this description see [Vaz, Witten and Singh, section II](https://arxiv.org/pdf/gr-qc/0112024#page=3).
[VacuumSource](FromAxioms/VacuumSource.lean) specifies these matter equations
and checks the stress formula using the inverse-metric variation and the
volume term. The gravitational law of this model is

$$
 G_{ab}+\Lambda g_{ab}
  =8\pi G\left(T_{ab}-\tfrac14 g_{ab}\,g^{cd}T_{cd}\right).
$$

A shift by $C$ changes the stress by $C g_{ab}$ and its trace by
$4C$. The two changes cancel exactly. The theorem `shift_iff` preserves
the whole solution with both fields and all initial data fixed.
`covariance` checks all three equations under arbitrary coordinate
overlaps satisfying the chain rule and the inverse Jacobian identities.

On the null constraint the projected stress is $\rho\,d\phi\otimes d\phi$.
Its divergence vanishes by the current equation and
$\nabla^a\phi\,\nabla_a\nabla_b\phi=\tfrac12\nabla_b X=0$.
This matter choice is important. Projecting a general conserved stress
with variable trace would introduce a nonzero gradient in the divergence.

## A solution with localized positive mass

Use a smooth increasing step $S$ equal to zero on $v\le0$ and one on
$v\ge1$. Write $v$ for minus retarded time. On $r>0$ set

$$
 \begin{aligned}
 ds^2 &=-f\,dv^2+2\,dv\,dr+r^2 d\Omega^2,\\
 f &=1-2GM S(v)/r-H^2r^2,\\
 \phi&=v, \qquad \rho=\frac{M S'(v)}{4\pi r^2}.
 \end{aligned}
$$

This is the outgoing version of the
[Vaidya–de Sitter metric](https://arxiv.org/pdf/gr-qc/9903083#page=3).
[Vaidya](FromAxioms/Vaidya.lean) computes the Levi-Civita connection, Ricci
tensor and angular curvature from the metric. The resulting equation is

$$
 G_{ab}+3H^2g_{ab}
   = \frac{2GM S'(v)}{r^2}\,(dv)_a(dv)_b.
$$

The mixed radial component fixes $3H^2=\Lambda$.
[VacuumPulse](FromAxioms/VacuumPulse.lean) verifies the matter equations,
including the radial dilution of the current, and the full metric equation.
Since $S'\ge0$, the density is nonnegative. The flux through each
sphere is $\int_0^1 4\pi r^2\rho\,dv=M$. The integration constant
in the empty interior is zero, so the pulse accounts for the exterior mass.

## Measuring both effects

[VacuumExpansion](FromAxioms/VacuumExpansion.lean) changes coordinates by

$$
 v=H^{-1}\log(1+Hr)-t,\qquad r=e^{Ht}\chi .
$$

For every $t>0$ the source is confined to the annulus with radii
$(e^{Ht}-1)/H$ and $(e^{H(t+1)}-1)/H$. It is positive somewhere
on every such slice. The radial metric on the slice is positive for every
nonzero radial tangent and the angular block is positive. For
$0<H\chi<1$ each comoving worldline eventually lies inside the shell,
where the metric becomes

$$
 -dt^2+e^{2Ht}(d\chi^2+\chi^2 d\Omega^2).
$$

The instrument uses $\sqrt{g_{\theta\theta}}/\chi$ as its scale and
divides its logarithmic derivative by the proper time per unit coordinate
time. The latter is eventually one. The measured rate tends to $H$.

[VacuumEnergy](FromAxioms/VacuumEnergy.lean) compares the angular curvature
with the empty solution. At $v\ge1$ the difference is strictly positive.
On the expanding spheres $v=2$, the raw signal falls as $r^{-3}$.
The gravitational response used in the target is the measured mass
coefficient $r^3\Delta K/2=GM$, which stays positive. The proof takes
the late-time limits before removing the cutoff. For example, the bare
term can be $-\int_0^{K_{\rm cut}} k^3/(4\pi^2)\,dk$, whose magnitude
diverges quartically. The shift and cutoff affect only a spacetime constant.

## Scope and verification

The trace-free source is a chosen gravitational coupling. Ordinary
Einstein gravity coupled to the entire shifted stress would retain the
extra metric term. The model fits a supplied positive interval by choosing
$\Lambda$. It gives no prediction for its size. The proof concerns
smooth coordinate patches and a finite-energy radiation shell. It makes
no claim of a quantum completion, stability under changes of other couplings,
or a cosmology of realistic massive matter.

From the `lean` directory, check the modules and the current target in an
isolated output directory.

```sh
lake build FromAxioms.VacuumEnergy FromAxioms.AreaCapacity FromAxioms.NoisyBell \
  FromAxioms.Measurement FromAxioms.Charges FromAxioms.ManyBitPauli
(
  set -eu
  out=$(mktemp -d "$PWD/.lake/vacuum-check.XXXXXXXX")
  trap 'rm -rf "$out"' EXIT
  export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
  lean -o "$out/UnsolvedTargets.olean" UnsolvedTargets.lean
  lean -DwarningAsError=true CheckVacuumEnergy.lean
)
```

The final two declarations check the classical benchmark with an arbitrary
cutoff function and with the explicit divergent example. All printed
dependencies should be among `propext`, `Classical.choice` and `Quot.sound`.
