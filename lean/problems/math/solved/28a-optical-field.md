# Geometrical optics directly from the Maxwell field

[`smooth_optics`](../../../math/OpticalNormalization.lean) works on a regular
wave patch in positive time signature. The phase $S$ has $k=dS$ with
some nonvanishing component, and the leading two-form $F$ is nonzero
at every point. Write $H$ for the first correction in powers of
$(i\omega)^{-1}$. Equivalently, one works with real quadratures.
The two top orders of the source-free field equations are
$$
 k\wedge F=0,\quad \iota_{k^\sharp}F=0,\qquad
 dF+k\wedge H=0,\quad \nabla^iF_{ij}+k^iH_{ij}=0 .
$$

* The [principal equations](../../../math/OpticalSymbol.lean) imply
  $F=k\wedge a$, $k^2=0$ and $k\cdot a=0$. All representatives are
  $a+v k$. The null gradient is affinely geodesic by the
  [Hessian identity](../../../math/OpticalPhase.lean).
* The [correction equations](../../../math/OpticalCorrection.lean)
  give $H=da+k\wedge b$. Substitution, equality of the mixed partials of
  $S$, and differentiation of $k\cdot a=0$ yield
  $2\nabla_k a+(\nabla\cdot k)a=z k$.
* [Metric compatibility](../../../math/OpticalIntensity.lean) gives
  $\nabla\cdot(I k^\sharp)=0$ for $I=-a\cdot a$. The intensity is
  gauge independent. The [stress tensor](../../../math/OpticalStress.lean)
  in the library's sign convention is $-I k\otimes k$.
* Orthogonally projecting $a$ along $k$ into a timelike observer's
  spatial subspace proves $I>0$. The unit transverse covector
  $e=a/\sqrt I$ is [parallel modulo the ray](../../../math/OpticalPolarization.lean).
  For every representative $e+v k$ its derivative along the ray is
  proportional to $k$.

The [algebraic version](../../../math/OpticalStress.lean) needs only
commuting real derivations, a torsion-free metric connection, a unit
phase component and trivial common annihilator of the leading field.
It works without a potential or a choice of Lorenz gauge.
