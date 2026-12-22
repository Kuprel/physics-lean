import math.InvariantChannels

/-!
# Relativistically normalized channels for scattering packets

The one-particle shell measure of `ShellMeasure` is d³p/E. We include
1/(2(2π)³) per particle, take products, and divide by the factorial
of the multiplicity of each indistinguishable species. Discrete labels
such as polarization are separate summands. Conservation of total
four-momentum acts in the transition kernel.
-/
namespace Theory.Optical
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open SpinFrame

def normalization := ENNReal.ofReal (1 / (2 * (2*Real.pi)^3))

def massive {m : ℝ} (hm : 0 < m) : Channel where
  X := Wigner.Shell m
  μ := normalization • ShellMeasure.massive hm
  transform A p := A • p
  invariant A := (ShellMeasure.massive_invariant hm A).smul_measure _

def massless : Channel where
  X := Wigner.Shell 0
  μ := normalization • ShellMeasure.light
  transform A p := A • p
  invariant A := (ShellMeasure.light_invariant A).smul_measure _

def twoScalars {m : ℝ} (hm : 0 < m) := ((massive hm).pair (massive hm)).identical 2

end
end Theory.Optical
