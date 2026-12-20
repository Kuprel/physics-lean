import math.EventAxisMetric
import math.EventRadialMatter

/-!
# The Einstein source from the aligned one-axis survey

All derivatives at the inner endpoint are taken from the outside.
No derivative of a source or prior matter equation is required.
The three values below include a factor of squared areal radius.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Optics

variable {I : Type*} (P : I → Pairs)

def first := derivWithin (lapse P) (Ici (edge P))
def second := derivWithin (first P) (Ici (edge P))
def half (r : ℝ) := derivWithin (scaleAt P) (Ici (√(edge P))) r / 2

def pressure (r : ℝ) := scaleAt P r * (lapse P (r^2) + 2*r^2*first P (r^2)) - 1
def density (r : ℝ) := -pressure P r - 2*r*half P r*lapse P (r^2)
def transverse (r : ℝ) :=
  scaleAt P r*r^2*(3*first P (r^2)+2*r^2*second P (r^2)) +
    half P r*r*(lapse P (r^2)+r^2*first P (r^2))

def dominant := ∀ r ≥ √(edge P), 0 ≤ density P r ∧
  |pressure P r| ≤ density P r ∧ |transverse P r| ≤ density P r

namespace Survey
variable {G : Exterior} {U : Factor G} {P : I → Pairs} (f : Survey P U)
include f

theorem one {x : ℝ} (v : G.p ≤ x) : first P x = G.A x / G.A G.p := by
  rw [first,f.photon]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici _ _ v)
  exact ((G.first x (G.hp.le.trans v)).div_const _).hasDerivWithinAt.congr_of_mem
    (fun _ b => f.profile b) v

theorem two {x : ℝ} (v : G.p ≤ x) : second P x = G.J x / G.A G.p := by
  rw [second,f.photon]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici _ _ v)
  exact ((G.second x (G.hp.le.trans v)).div_const _).hasDerivWithinAt.congr_of_mem
    (fun _ b => f.one b) v

theorem gradient {r : ℝ} (a : √G.p ≤ r) : half P r = U.E r * G.A G.p := by
  have t : HasDerivWithinAt (scaleAt P) (2*U.E r * G.A G.p) (Ici (√G.p)) r :=
    ((U.deriv r ((Optics.peak G).trans_le a)).mul_const _).hasDerivWithinAt.congr_of_mem
      (fun _ b => f.scale b) a
  rw [half,f.photon,t.derivWithin (uniqueDiffOn_Ici _ _ a)]
  ring

theorem matter {r : ℝ} (a : √G.p ≤ r) :
    density P r = U.density r ∧ pressure P r = U.pressure r ∧ transverse P r = U.transverse r := by
  have v := pow_le_pow_left₀ (sqrt_nonneg G.p) a 2
  rw [sq_sqrt G.p_pos.le] at v
  have b := G.rising _ G.hp.le
  have p : pressure P r = U.pressure r := by
    rw [pressure,Factor.pressure,f.scale a,f.profile v,f.one v]
    field_simp
  refine ⟨?_,p,?_⟩
  · rw [density,Factor.density,p,f.gradient a,f.profile v]
    field_simp
  · rw [transverse,Factor.transverse,f.scale a,f.gradient a,f.profile v,f.one v,f.two v]
    field_simp

theorem tensor {r : ℝ} (a : √G.p ≤ r) :
    r^2 • Radial.source r⁻¹ (G.F (r^2)) (U.D r) (r*G.A (r^2))
      (G.A (r^2)+2*r^2*G.J (r^2)) (U.E r) =
      ![-density P r,pressure P r,transverse P r,transverse P r] := by
  obtain ⟨u,v,w⟩ := f.matter a
  rw [u,v,w]
  exact U.source_at ((sqrt_pos.mpr G.p_pos).trans_le a)

theorem energy :
    dominant P ↔ ∀ r ≥ √G.p, 0 ≤ U.density r ∧
      |U.pressure r| ≤ U.density r ∧ |U.transverse r| ≤ U.density r := by
  rw [dominant,f.photon]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro a
  obtain ⟨u,v,w⟩ := f.matter a
  rw [u,v,w]

end Survey
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
