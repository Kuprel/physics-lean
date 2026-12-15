# From frame changes to particle energy

The proofs keep the signal protocol, the choice of units and the law of
motion separate. Here is where each enters.

1. `SignalAccess.slow_iff` uses every velocity of norm less than c.
   `SignalAccess.relay_iff` uses only light in every direction. A relay
   without a direct trip identifies the strict future even for a receiver
   at the same place. One spatial dimension suffices. Agreement on trips
   and inverse changes of frame give agreement on the order.
2. In finite spatial dimension at least two, the causal map can still
   have an overall dilation. `RodCalibration.dilation` gives an example.
   `RodCalibration.relativity` compares lengths of separations simultaneous
   in both frames. Such a nonzero separation always exists. The comparison
   fixes the dilation and gives reciprocal clock rates for the whole group.
3. `FreeAction.charges` differentiates the action −mc²Δτ at an endpoint.
   `Charges.unique` determines momentum and energy from their coefficients.
   `stationary_straight` characterizes stationary joints of timelike segments
   for positive mass. `signed_boost` checks both signs of the observer's
   velocity against the one-axis proof. `rest` and `low_speed` recover
   rest energy and the leading kinetic energy.
4. `ParticleFrames.energy_momentum_in_every_frame` uses one Lorentz matrix
   for displacements and charges and gives E² = |p|²c² + m²c⁴ with E > 0.
   `from_rest` and `onto` produce every point on `Wigner.Shell (m*c)`
   from the rest worldline under the full time-preserving Poincaré group.
   A subgroup need not reach every momentum.

This argument uses timelike paths. At a null displacement proper time is
zero and the derivative proof no longer applies.
