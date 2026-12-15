# Opposite light sheets and the mass of a slab

Start with an isolated body in Minkowski space. Work per unit transverse area,
then integrate over the transverse plane. Keep this part independent of gravity.

1. Fix a stationary, compactly supported conserved stress tensor and entropy
   current. Choose the rest frame, width L and null directions k± = (1, ±1, 0, 0).
   Normalize affine distance by the spatial coordinate and match area elements
   on the two initial cuts.
2. Integrate the current through both null slices. Use conservation and vanishing
   side flux, reversing x to L − x on the second slice. Prove equality of total
   entropy. Equal totals alone do not yield pointwise equality of the two profiles.
3. Expand T(k±,k±). The mixed term changes sign and longitudinal stress remains.
   Use static zero flux for pointwise matching. Integrate the divergence of
   x times the longitudinal momentum current, keeping boundary terms, to show
   cancellation of integrated longitudinal stress for an isolated body.
   Include the walls for a confined gas. Compare with the rest energy.
4. With gravity restored, supply the hypotheses of `Bekenstein.Slab` for each beam,
   including the area normalization, initial expansion and shear conditions.
   Use `paired_rays` and `bekenstein_bound` only after proving the profile match
   and integrability. Bound errors in replacing curved fluxes by the flat result.

Test a pressureless rest distribution and a stressed body with its supports omitted.
The latter should expose a boundary contribution.
