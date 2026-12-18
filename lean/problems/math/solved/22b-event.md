# When does the observer have a future horizon?

Fix an emission time s and a positive continuous scale factor on [s,∞).
The [finite interval bound](../../../math/HorizonCriterion.lean) applies the
fundamental theorem of calculus to the integral of 1/a. Among signals
arriving at t ≥ s, the largest possible comoving distance is

    D(t) = ∫ₛᵗ du/a(u).

An incoming null signal realizes this distance. A finite horizon means
the set of reachable distances is bounded above. This holds exactly when
D has a finite limit at infinity, equivalently when 1/a is integrable on
(s,∞). If R is the limit, the reachable distances form [0,R). Strict
growth excludes the endpoint, and continuity gives each smaller distance.
The corresponding proper radius at s is a(s)R.

[An accelerating example](../../../math/AcceleratingScale.lean) takes
a(t) = t log t on t > 1. Its first derivative is log t + 1 and its
second derivative is 1/t. Yet log(log t) is an unbounded primitive of
1/a(t), so there is no future event horizon at any s > 1.
