# A unitary free spin-two model with a uniform dispersion law

[`planck_scale_graviton_dispersion`](../../../math/GravitonDispersion.lean)
formalizes the [momentum-space construction](../GravitonDispersion.md).
All scales in Lean are arbitrary positive real parameters. In the
notation of the question, set $h=\hbar$ and $s=G h$.

* Use the [two transverse tensor helicities](30a-tensor-helicity.md) and
  the [frequency of the quadratic oscillator](30b-dispersion-law.md).
* The [symmetric Fock space](30c-symmetric-energy.md) has one-particle
  measure given by Lebesgue measure on the allowed momenta times
  counting measure on the two labels. The energy is
  $E_n=h\sum_i\omega(|k_i|)$. It is positive semidefinite, densely
  defined and self-adjoint on its maximal square-integrability domain.
  The exact evolution multiplies by $e^{-itE_n/h}$, is unitary at all
  times, and solves the Schrödinger equation on the domain.
* [One-particle packets](30d-tensor-packets.md) resolve both helicities
  throughout the common low-energy interval. For
  $0<q=G h |k|^2\le1/2$, the residual after subtracting $1+q$ is
  $r q^2$ with $0\le r\le1$. This gives $(\alpha,C,q_0)=(1,1,1/2)$
  in the [archived predicate](../../../checks/CheckSolvedTargets.lean).

This is an existence result for a free model in a preferred frame.
The coefficient comes from the chosen gradient energy.
