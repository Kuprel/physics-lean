# A massless mode from a broken global symmetry

Let \(x=\phi(0)\) be the vector created by a smeared self-adjoint scalar
order parameter. Spontaneous breaking means a nonzero derivative of its
vacuum expectation along the symmetry orbit. The global current generates
this variation in the limit of cutoff charge commutators. This hypothesis
does not require a well-defined charge operator in the broken vacuum.

1. Use the [cyclic translation representation](../../../math/TranslationSpectrum.lean)
   of \(x\) and project the smeared current vectors into it. A strong
   translation derivative acts as multiplication by \(i p_\mu\), as
   [proved by difference quotients](../../../math/MixedSpectrum.lean).
2. The spectral hypotheses are positive energy and little-group covariance
   of the mixed vector-scalar density for common smearings. Infinitesimal
   rotations and boosts fixing \(p\) imply \(p^0 j^i=p^i j^0\).
   At the origin boost invariance forces the vector to vanish.
   [Conservation](../../../math/GoldstoneCurrent.lean) supplies
   \(p^0j^0-\mathbf p\cdot\mathbf j=0\). Therefore a nonzero charge
   component has \(p^0>0\) and \(p^2=0\).
3. The [spectral projection](../../../math/Goldstone.lean) of \(x\) onto
   that shell preserves every cutoff charge matrix element. If it were
   zero the limiting commutator would vanish. Thus the projection is a
   nonzero state and the invariant squared-mass distribution has a
   positive atom at zero. No isolation from a continuum is required.

A pure gauge change in the kernel of the map to physical states fixes
the physical one-point function. Its derivative is zero, so this action
cannot supply the broken global symmetry hypothesis.
