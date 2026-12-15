# From frame changes to particle energy

The goal is a mass-shell theorem for arbitrary inertial observers. Keep its three
physical inputs separate so their logical roles can be tested.

1. Specify signal access and the spatial dimension. Derive preservation of the
   timelike order in both directions, or use lightlike separation to establish
   the order. Take the Poincaré transformation up to scale from `CausalLorentz.zeeman`.
   Use a dilation as the test that cone preservation alone leaves a free scale.
2. Calibrate the clocks throughout the group. Compare symmetry of transverse rods
   with a shared massive clock of fixed proper frequency. The latter construction
   takes the existence of a massive particle as an input. Use the resulting scale
   to specialize `Causality.poincare_3d`.
3. Vary the free proper-time action under translations and identify the conserved
   charges with four-momentum. Prove preservation of its norm and of the future
   branch. Match the one-axis conventions of `Relativity.energy_momentum_lorentz`
   and the four-vector used by `Wigner.Shell`. Restore c before taking the rest
   and low-speed limits.

As a regression case use two signed velocities in opposite directions.
The velocity of a body at rest as seen by a moving observer has the opposite
sign from the observer's velocity. Treat massless motion separately since
proper time vanishes along a null trajectory.
