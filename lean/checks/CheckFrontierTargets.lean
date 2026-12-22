import physics.UnsolvedTargets

/-! Type and axiom checks for the open questions. This file proves no physical claims. -/
set_option autoImplicit false

-- U24 odd-wall-localization
#check @UnsolvedTargets.oddWallLocalization
#print axioms UnsolvedTargets.oddWallLocalization

-- U25 wilson-volume-uniqueness
#check @UnsolvedTargets.wilsonVolumeUniqueness
#print axioms UnsolvedTargets.wilsonVolumeUniqueness

-- U26 lightest-scalar-glueball
#check @UnsolvedTargets.lightestScalarGlueball
#print axioms UnsolvedTargets.lightestScalarGlueball

-- U27 confining-string-force
#check @UnsolvedTargets.confiningStringForce
#print axioms UnsolvedTargets.confiningStringForce

-- U28 planar-wilson-expansion
#check @UnsolvedTargets.planarWilsonExpansion
#print axioms UnsolvedTargets.planarWilsonExpansion

-- U29 massive-adjoint-decoupling
#check @UnsolvedTargets.massiveAdjointDecoupling
#print axioms UnsolvedTargets.massiveAdjointDecoupling

-- U30 self-dual-scalar-maximum
#check @UnsolvedTargets.selfDualScalarMaximum
#print axioms UnsolvedTargets.selfDualScalarMaximum

-- U31 ads-black-hole-degeneracy
#check @UnsolvedTargets.adsBlackHoleDegeneracy
#print axioms UnsolvedTargets.adsBlackHoleDegeneracy

-- U32 nonlinear-ads-concentration
#check @UnsolvedTargets.nonlinearAdSConcentration
#print axioms UnsolvedTargets.nonlinearAdSConcentration

-- This projection must have the C-infinity regularity type exactly.
open scoped ContDiff in
example (s : UnsolvedTargets.AdSDynamics.Evolution) :
    ContDiff ℝ ∞ s.A := s.smooth s.A (by simp)
