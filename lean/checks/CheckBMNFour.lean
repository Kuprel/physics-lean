import physics.BMNFourExample
import physics.BMNWrapWorldsheet

/-! # A length threshold for the fourth-order energy test -/
namespace CheckBMNFour
set_option autoImplicit false
open Theory.PlaneWave Filter Topology Real MeasureTheory

theorem constants :
    (BES.zetaSum 3 : ℂ) = riemannZeta 3 ∧ (BES.zetaSum 5 : ℂ) = riemannZeta 5 :=
  ⟨by simpa using BES.zeta_identity (p := 3) (by decide),
   by simpa using BES.zeta_identity (p := 5) (by decide)⟩

theorem five (δ t b : ℝ) :
    (FourLoop.Spectrum 3 (4*BES.zetaSum 3) δ t b ↔
      b = 0 ∨ b = 8*t-24*t^2+136*t^3-(920+128*BES.zetaSum 3)*t^4) ∧
    FourLoop.Passes 3 1 (4*BES.zetaSum 3) δ ∧ ¬ FourLoop.Passes 3 1 0 δ := by
  simp only [FourLoop.five_spectrum,FourLoop.passes_iff (by decide : 3 ≤ 3)
    (by decide : 0 < 1) (by decide),FourLoop.dressingValue,FourLoop.energy5]
  have h := BES.zeta_pos (p := 3) (by decide)
  rw [show 32*(4*BES.zetaSum 3) = 128*BES.zetaSum 3 by ring]
  exact ⟨Iff.rfl,trivial,by linarith⟩

theorem four (η t b : ℝ) :
    (Wrapping.Spectrum (4*BES.zetaSum 3) (-4) η (BES.zetaSum 3) (BES.zetaSum 5) 1 t b ↔
      b = 0 ∨ b = 12*t-48*t^2+336*t^3+Wrapping.stringCoeff*t^4) ∧
    HasSum (fun m : ℕ => (∫ x, (Wrapping.forward ((m:ℝ)+1) x).re)/(2*π))
      (324+864*BES.zetaSum 3-1440*BES.zetaSum 5) := by
  rw [Wrapping.coefficients_equal]
  refine ⟨Wrapping.physical_spectrum η t b,?_⟩
  convert Wrapping.worldsheet using 1
  unfold Wrapping.gaugeCoeff Wrapping.asymptoticCoeff
  ring

theorem finite_size (r : ℝ) :
    Tendsto (fun g => (Wrapping.prediction r g-Wrapping.gaugeEnergy (factor 2*g))/
      (factor 2*g)^4) (𝓝[>] 0) (𝓝 0) ↔ r = 1 :=
  Wrapping.finite_size_iff r

#print axioms FourLoop.Five.reduce
#print axioms FourLoop.spectrum_iff
#print axioms FourLoop.branches
#print axioms FourLoop.exact_residual
#print axioms FourLoop.residual_dot
#print axioms FourLoop.particle_shift
#print axioms FourLoop.match_iff
#print axioms FourLoop.passes_iff
#print axioms FourLoop.two_limits
#print axioms FourLoop.five_prediction
#print axioms FourLoop.rational_short
#print axioms Wrapping.physical_spectrum
#print axioms Wrapping.product
#print axioms Wrapping.partial_fractions
#print axioms Wrapping.single_charge
#print axioms Wrapping.integrated
#print axioms Wrapping.worldsheet
#print axioms Wrapping.without_wrapping
#print axioms Wrapping.konishi
#print axioms Wrapping.cutoff
#print axioms Wrapping.width
#print axioms Wrapping.twelve
#print axioms constants
#print axioms five
#print axioms four
#print axioms finite_size

end CheckBMNFour
