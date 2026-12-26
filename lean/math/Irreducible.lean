import Mathlib

/-!
# Definitions of Mathlib that stay folded

Mathlib hides the bodies of some definitions from other modules: the
operations and the order on the real numbers, integrals, derivatives,
neighbourhoods and others. A file without the `module` header, like the files
here, still sees them, and Lean would then unfold a real number down to its
Cauchy sequence whenever it compares two terms. This file marks these
definitions as irreducible, which is what they were in earlier versions of
Mathlib. It only guides the search for proofs. It changes no definition, and
the checked proofs do not depend on it.
-/

open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv' Real.lt Real.le Real.sup
  Real.inf from Mathlib.Basic.Real.Basic

set_option allowUnsafeReducibility true

attribute [irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv' Real.lt Real.le
  Real.sup Real.inf

attribute [irreducible] nhds tprod tsum finprod finsum Asymptotics.IsBigOWith Asymptotics.IsBigO
  Asymptotics.IsLittleO Metric.hausdorffEDist PiNat.firstDiff

attribute [irreducible] tangentConeAt fderivWithin fderiv minSmoothness Complex.exp NormedSpace.exp
  cfc cfcₙ curveIntegral curveIntegralFun

attribute [irreducible] MeasureTheory.lintegral MeasureTheory.integral MeasureTheory.L1.integral
  MeasureTheory.toMeasurable MeasureTheory.Measure.map MeasureTheory.Measure.prod
  MeasureTheory.Measure.pi MeasureTheory.Measure.rnDeriv MeasureTheory.Measure.singularPart
  MeasureTheory.Measure.condKernel StieltjesFunction.measure Module.Basis.addHaar
  AlternatingMap.measure IsUnifLocDoublingMeasure.vitaliFamily MeasureTheory.AnalyticSet
  MeasureTheory.condExp MeasureTheory.condLExp

attribute [irreducible] ProbabilityTheory.Kernel.compProd ProbabilityTheory.Kernel.parallelComp
  ProbabilityTheory.Kernel.condKernel ProbabilityTheory.Kernel.rnDeriv
  ProbabilityTheory.Kernel.singularPart ProbabilityTheory.condDistrib
  ProbabilityTheory.condExpKernel InformationTheory.klDiv

attribute [irreducible] Module.rank LinearMap.detAux LinearMap.det Span.repr Polynomial.eval₂
  Polynomial.smeval FreeAlgebra.ι FreeAlgebra.lift TensorAlgebra.ι TensorProduct.gradedMul
  RingQuot.mkRingHom RingQuot.preLift RingQuot.lift RingQuot.mkAlgHom RingQuot.preLiftAlgHom
  RingQuot.liftAlgHom

attribute [irreducible] stdOrthonormalBasis DirectSum.IsInternal.sigmaOrthonormalBasisIndexEquiv
  DirectSum.IsInternal.subordinateOrthonormalBasis
  DirectSum.IsInternal.subordinateOrthonormalBasisIndex LinearMap.IsSymmetric.eigenvalues
  LinearMap.IsSymmetric.eigenvectorBasis Orientation.volumeForm Orientation.areaForm
  Orientation.rightAngleRotationAux₁ Orientation.rightAngleRotation
  ContinuousLinearMap.nonlinearRightInverseOfSurjective
