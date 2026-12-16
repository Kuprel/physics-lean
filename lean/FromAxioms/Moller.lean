import FromAxioms.MollerTraces

/-!
# Unpolarized tree-level electron-electron scattering

Use the two QED photon diagrams, the completeness numerators G(p)+m,
and the spin-summed trace rule. Average over four initial spins.
Here dσ/dΩ counts identical final states once over the full sphere.
For an electron tagged by hemisphere use twice this density over
one hemisphere. The forward and backward photon poles are excluded.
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

/-- The integrated two-body shell measure is isotropic in the
center-of-mass frame. Divide by 4π per solid angle and by 2! for
the two orderings of an identical outgoing pair. -/
def mollerWindow (α m E z δ : ℝ) :=
  phaseWindow m E δ * (spinAverage α m E z / (4*π*2*incomingFlux m E))

def moller (α m s z : ℝ) := limUnder (𝓝[>] 0) (mollerWindow α m (√s) z)

def transfer (m s z : ℝ) := -(s-4*m^2)/2 * (1-z)

variable {s m E z : ℝ}

theorem on_shell (hm : 0 < m) (hE : 2*m < E) (z : ℝ) :
    exchange (radius m E) z = transfer m (E^2) z := by
  rw [exchange,radius_sq hm hE,transfer]
  ring

theorem moller_density (hm : 0 < m) (hE : 2*m < E) (hz : z ∈ Ioo (-1:ℝ) 1) (α : ℝ) :
    Tendsto (mollerWindow α m E z) (𝓝[>] 0)
      (𝓝 (α^2/(4*E^2) * mollerFactor m (E^2) (transfer m (E^2) z) (transfer m (E^2) (-z)))) := by
  have he : 0 < E := by linarith
  have hb : 0 < beta m E := (beta_bounds hm hE).1
  have ht := (phase_space hm hE).mul_const (spinAverage α m E z / (4*π*2*incomingFlux m E))
  have h : beta m E / (8*π) * (spinAverage α m E z / (4*π*2*incomingFlux m E)) =
      α^2/(4*E^2) * mollerFactor m (E^2) (transfer m (E^2) z) (transfer m (E^2) (-z)) := by
    rw [massive_flux hm hE,spin_average hm hE hz,on_shell hm hE,on_shell hm hE]
    field_simp
    ring
  rw [h] at ht
  exact ht

theorem moller_law (hm : 0 < m) (hs : 4*m^2 < s) (hz : z ∈ Ioo (-1:ℝ) 1) (α : ℝ) :
    moller α m s z = α^2/(4*s) * mollerFactor m s (transfer m s z) (transfer m s (-z)) := by
  have hp : 0 < s := by nlinarith
  have h := (moller_density hm (Real.lt_sqrt_of_sq_lt (by linarith : (2*m)^2 < s)) hz α).limUnder_eq
  rw [sq_sqrt hp.le] at h
  exact h

theorem identical (hm : 0 < m) (hs : 4*m^2 < s) (hz : z ∈ Ioo (-1:ℝ) 1) (α : ℝ) :
    moller α m s (-z) = moller α m s z := by
  have hn : -z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.2],by linarith [hz.1]⟩
  rw [moller_law hm hs hn,moller_law hm hs hz,neg_neg,mollerFactor,mollerFactor,
    add_comm (_ / _) (_ / _),mul_comm (transfer m s (-z)) (transfer m s z)]

/-- Explicit invariant form. At either pole the differential cross
section is singular. Both denominators below are strictly nonzero. -/
theorem moller_cross_section (hm : 0 < m) (hs : 4*m^2 < s)
    (hz : z ∈ Ioo (-1:ℝ) 1) (α : ℝ) :
    let t := transfer m s z
    let u := transfer m s (-z)
    t < 0 ∧ u < 0 ∧ s+t+u = 4*m^2 ∧
    moller α m s z = α^2/(4*s) *
      (((s-2*m^2)^2+(u-2*m^2)^2+4*m^2*t)/t^2 +
       ((s-2*m^2)^2+(t-2*m^2)^2+4*m^2*u)/u^2 +
       2*(s^2-8*m^2*s+12*m^4)/(t*u)) := by
  have hp : 0 < s := by nlinarith
  have hE := Real.lt_sqrt_of_sq_lt (by linarith : (2*m)^2 < s)
  have ht := off_poles hm hE hz
  rw [on_shell hm hE,on_shell hm hE,sq_sqrt hp.le] at ht
  refine ⟨ht.1,ht.2,?_,moller_law hm hs hz α⟩
  unfold transfer
  ring


end
end FromAxioms.LeptonScattering
