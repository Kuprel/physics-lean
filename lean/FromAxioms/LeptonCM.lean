import FromAxioms.LeptonContraction
import FromAxioms.ScalarPhaseSpace
import FromAxioms.BeamFlux

/-!
# Center-of-mass kinematics and the muon angular distribution

E is the total energy and z is the scattering cosine. Neglect the
electron mass. Use distinct final particles, the rationalized charge
e² = 4πα, the photon propagator 1/E², and average over the four
incoming spin states.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset
open Optical Real Set Filter Topology MeasureTheory

def beam (E : ℝ) : Four := ![E/2,0,0,E/2]
def target (E : ℝ) : Four := ![E/2,0,0,-(E/2)]
def final₁ (E r z : ℝ) : Four := ![E/2,r*√(1-z^2),0,r*z]
def final₂ (E r z : ℝ) : Four := ![E/2,-(r*√(1-z^2)),0,-(r*z)]
def flux (E : ℝ) := PacketScattering.invariant (beam E) (target E)

theorem cm_flux (E : ℝ) : flux E = 2*E^2 := by
  simp [flux,PacketScattering.invariant,Wigner.interval,beam,target,Forces.vec4_2,Forces.vec4_3]
  rw [Real.sqrt_sq_eq_abs]
  simp [abs_div]
  ring

theorem mass_shell {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (E r : ℝ) :
    beam E + target E = final₁ E r z + final₂ E r z ∧
    dot (final₁ E r z) (final₁ E r z) = -(E^2/4-r^2) ∧
    dot (final₂ E r z) (final₂ E r z) = -(E^2/4-r^2) := by
  have he : 0 ≤ 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  refine ⟨?_,?_⟩
  · ext i
    fin_cases i <;> simp [beam,target,final₁,final₂]
  · simp only [QED.dot_expand,final₁,final₂,Forces.vec4_0,Forces.vec4_1,Forces.vec4_2,Forces.vec4_3]
    constructor <;> ring_nf <;> rw [Real.sq_sqrt he] <;> ring

def intensity (α m E z : ℝ) :=
  (4*π*α)^2/(4*E^4) *
    (pair (beam E) (target E) (final₁ E (radius m E) z) (final₂ E (radius m E) z) m).re

theorem contraction (E m r z : ℝ) :
    pair (beam E) (target E) (final₁ E r z) (final₂ E r z) m =
      ((4*E^4+16*E^2*(r^2*z^2+m^2) : ℝ) : ℂ) := by
  rw [pair_value]
  simp [g,QED.dot_expand,beam,target,final₁,final₂,Forces.vec4_2,Forces.vec4_3]
  ring

theorem angular_law {m E : ℝ} (hm : 0 < m) (hE : 2*m < E) (α z : ℝ) :
    intensity α m E z = (4*π*α)^2 * ((1+4*m^2/E^2) + (1-4*m^2/E^2)*z^2) := by
  have he : 0 < E := by linarith
  rw [intensity,contraction,Complex.ofReal_re,radius_sq hm hE]
  field_simp
  ring


end
end FromAxioms.LeptonScattering
