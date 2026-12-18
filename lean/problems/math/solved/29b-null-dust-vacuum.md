# A spherical pulse with a regulator-independent gravitational signal

[`null_dust_vacuum_shift`](../../../math/NullDustVacuum.lean) fixes
three arbitrary positive parameters $G,M,\Lambda$ and sets
$H=\sqrt{\Lambda/3}$ once.

The [Vaidya computation](../../../math/Vaidya.lean) and
[smooth pulse](../../../math/VacuumPulse.lean) give a Lorentzian metric
on a positive-radius spherical chart. In the null coordinate $v$,
the mass profile is $GM f(v)$ with $f$ a smooth transition from zero
to one on $[0,1]$. The nonnegative density
$M f'(v)/(4\pi r^2)$ integrates to $M$ across each sphere. Its phase
is null, its current is conserved, and the trace-free Einstein equation
holds at every bare level.

The two readings use this same solution.

* The [comoving metric](../../../math/VacuumExpansion.lean) gives angular
  scale $e^{Ht}$. For every fixed $\chi>0$, the correction to the square
  of the proper-time clock rate is bounded in magnitude by
  $2GM/r(t)$, where $r(t)=\chi e^{Ht}$. Thus the clock rate tends to
  one, and the expansion measured in proper time tends to $H$.
* At any angular coordinates the sectional curvature is
  $H^2 + 2GM f(v)/r^3$. The comparison is with the zero-mass solution
  at the same bare level. The excess is $2GM/r^3$ outside the shell
  ($v\ge 1$) and zero in the empty interior ($v\le 0$).

The [solution-set equality](29a-vacuum-shifts.md) holds separately for
each $a+\sum_{j=0}^n b_j(K)$. Both readings are independent of that
level. `joint_limit` works along every sequence, and `simultaneous`
also lets the comoving observation time go to infinity along the
sequence. `repeated_quartic` verifies a divergent example in which
every summand depends on the cutoff.

This classical calculation uses the given trace-free coupling and the
specified $\Lambda$. It supplies no prediction for the value of $\Lambda$.
