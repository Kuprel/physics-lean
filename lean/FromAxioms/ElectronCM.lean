import FromAxioms.LeptonCM

/-!
# Elastic electron scattering in the center-of-mass frame

E is the total incoming energy, r the common momentum magnitude and
z the angle cosine. The sign in the propagator invariant uses time
positive, opposite to Soft.dot.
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

def incoming₁ (E r : ℝ) : Four := ![E/2,0,0,r]
def incoming₂ (E r : ℝ) : Four := ![E/2,0,0,-r]
def exchange (r z : ℝ) := -2*r^2*(1-z)
def incomingFlux (m E : ℝ) := PacketScattering.invariant
  (incoming₁ E (radius m E)) (incoming₂ E (radius m E))

variable {m E z : ℝ}

theorem elastic (hm : 0 < m) (hE : 2*m < E) (hz : z ∈ Icc (-1:ℝ) 1) :
    let r := radius m E
    let a := incoming₁ E r
    let b := incoming₂ E r
    let c := final₁ E r z
    let d := final₂ E r z
    a+b = c+d ∧ dot a a = -m^2 ∧ dot b b = -m^2 ∧ dot c c = -m^2 ∧ dot d d = -m^2 := by
  obtain ⟨hx,hc,hd⟩ := mass_shell hz E (radius m E)
  rw [radius_sq hm hE] at hc hd
  have h (r : ℝ) : incoming₁ E r + incoming₂ E r = beam E + target E := by
    ext i
    fin_cases i <;> simp [incoming₁,incoming₂,beam,target]
  refine ⟨(h _).trans hx,?_,?_,by simpa using hc,by simpa using hd⟩ <;>
    simp [QED.dot_expand,incoming₁,incoming₂,Forces.vec4_2,Forces.vec4_3] <;>
    ring_nf <;> rw [radius_sq hm hE] <;> ring

theorem transfers (hz : z ∈ Icc (-1:ℝ) 1) (E r : ℝ) :
    let a := incoming₁ E r
    let c := final₁ E r z
    let d := final₂ E r z
    (-dot (a-c) (a-c)) = exchange r z ∧ -dot (a-d) (a-d) = exchange r (-z) := by
  have he : 0 ≤ 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  simp [QED.dot_expand,incoming₁,final₁,final₂,Forces.vec4_2,Forces.vec4_3,exchange]
  constructor <;> ring_nf <;> rw [Real.sq_sqrt he] <;> ring

theorem elastic_products (hz : z ∈ Icc (-1:ℝ) 1) (E r : ℝ) :
    let a := incoming₁ E r
    let b := incoming₂ E r
    let c := final₁ E r z
    let d := final₂ E r z
    g a b = ((E^2/4+r^2:ℝ) : ℂ) ∧ g c d = g a b ∧
    g c a = ((E^2/4-r^2*z:ℝ) : ℂ) ∧ g d b = g c a ∧
    g a d = ((E^2/4+r^2*z:ℝ) : ℂ) ∧ g c b = g a d := by
  have he : 0 ≤ 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  have hs : ((√(1-z^2):ℝ):ℂ)^2 = 1-(z:ℂ)^2 := by exact_mod_cast Real.sq_sqrt he
  simp [g,QED.dot_expand,incoming₁,incoming₂,final₁,final₂,Forces.vec4_2,Forces.vec4_3]
  repeat' apply And.intro
  all_goals ring_nf
  all_goals rw [hs]; ring

theorem massive_flux (hm : 0 < m) (hE : 2*m < E) :
    incomingFlux m E = 2*E^2*beta m E := by
  have hp : 0 < E := by linarith
  have hr : 0 < radius m E := Real.sqrt_pos.mpr (above hm hE)
  simp [incomingFlux,PacketScattering.invariant,Wigner.interval,incoming₁,incoming₂,
    Forces.vec4_2,Forces.vec4_3,beta]
  ring_nf
  rw [← mul_pow,Real.sqrt_sq (by positivity)]
  field_simp



end
end FromAxioms.LeptonScattering
