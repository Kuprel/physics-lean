# Cardy counting and the BTZ horizon

Separate the asymptotic state count, the energy calibration and the horizon calculation.
The target for counting is the leading logarithm of a number of states in a specified
energy window. The algebraic comparison in `BTZ.rotating_cardy` is exact for the
leading expression.

1. Start with a unitary two-dimensional CFT on a circle, a discrete spectrum with
   finite multiplicities, a unique vacuum, a positive gap and a convergent modular
   invariant partition function. Use cylinder energies shifted by −c/24 on each side.
   Show vacuum dominance at low temperature with a remainder bound.
2. Use modular inversion for the high-temperature asymptotic. First prove an upper
   bound on the number in a window by a Boltzmann weight. Obtain the lower bound by
   controlling both tails of the tilted sum. State the allowed growth of the window
   and keep both chiral energies large. Require a justified continuation for
   independent left and right inverse temperatures.
3. Normalize the conserved charges on global AdS and the BTZ family in the same
   convention. Derive the vacuum energy and compare it with `BTZ.thermalAdS`.
   Use `AdSSymmetry.btz_scale`, `AdSSymmetry.central_charge` and
   `BTZ.chiral_energies` to specialize the asymptotic to (ML ± J)/2.
4. In the frame of the outer horizon generator derive the regular Euclidean period
   at a simple zero. Use `BTZ.first_law` with a reference entropy to fix the
   integration constant. Compare with the count only where both estimates apply.

Check J = 0 and both signs of J. At extremality one chiral energy vanishes.
The algebraic identity extends there, while this counting argument needs a new estimate.
