# Resolving the modes with normalizable packets

Use Lebesgue measure on the allowed momenta times counting measure on the
two tensor helicities. At any nonzero $k$ with $s|k|^2\le1/2$,
a sufficiently small ball around $k$ lies inside the regulator for
every choice of helicity. Such a ball has positive finite measure.

[`measure_single`](../../../math/SinglePackets.lean) shows that the
one-particle subset over a measurable region of labels has exactly its
one-particle measure in the full Fock space. The indicator of a positive
finite band of bounded energy is a nonzero vector in the Hamiltonian
domain.

For either helicity and every $\delta>0$,
[`resolve`](../../../math/TensorPackets.lean) constructs such a vector
$u$ supported only at that helicity within $\delta$ of $k$ and satisfying
$$
   \|(H-h\omega(|k|))u\|\le\delta\|u\|.
$$
This identifies the energy by arbitrarily narrow normalizable packets.
No mass is assigned to an individual point in continuous momentum space.
