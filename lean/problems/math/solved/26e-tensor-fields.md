# The four-dimensional Maxwell equations

The signature is positive in the time direction. Write the metric as
$g = l(dt^2-h)$ with $l>0$ and $h$ the optical metric of the
[energy frame](26d-maxwell-flux.md). Let $G=h/\sqrt{\det h}$.
The electric and magnetic flux densities are $D$ and $B$.

* [Raising both indices](../../../math/MaxwellHodge.lean) and
  [computing the determinant](../../../math/MaxwellFourTensor.lean)
  give $F_{0i}=(GD)_i$, $F_{ij}=-\epsilon_{ijk} B^k$ and
  $\sqrt{-\det g} F^{i0}=D^i$,
  $\sqrt{-\det g} F^{ij}=-\epsilon_{ijk}(GB)_k$.
  The conformal factor cancels in four dimensions.
  `reconstruct` and `flux_injective` show every alternating tensor occurs
  exactly once.
* The [source](../../../math/MaxwellDivergence.lean) and
  [exterior derivative](../../../math/MaxwellExterior.lean) calculations
  give the two evolution equations and the two Gauss constraints.
  `gauge` proves $d(A+d\chi)=dA$ and `closed_curvature` proves $d^2 A=0$.
  These formulas can be used in each chart. No global potential is required.
* [`tensor_iff` and `laws_iff`](../../../math/MaxwellTensorLaws.lean)
  prove equivalence for smooth fields, including smoothness of the inverse.
  The [covariant formulation](../../../math/MaxwellCovariant.lean) needs
  only zero torsion and preservation of the given volume density.
  In particular the contraction of a symmetric pair of connection
  coefficients with the alternating tensor vanishes. Thus the source
  equation is $\partial_a(\sqrt{-\det g}F^{ab})=\sqrt{-\det g}J^b$,
  with the ordinary current $J$ distinguished from its density.
