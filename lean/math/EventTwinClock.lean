import math.EventTwinEnergy
import math.EventAreaAmbiguity
import math.EventTwoForecast

/-!
# A single experiment cannot determine the area under dominant energy

Two distinct spherical exteriors give exactly the same tidal history,
and so the same raw clock tables at every time in every orientation.
Even a decoder given the time labels and the entire history would fail.
-/

namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Orbital JacobiEvolution.Coupled Set Filter Topology Matrix

def localA := model.site 27 outside
def localB := vacuum.site 36 (by norm_num [vacuum])

theorem twin_q : localA.q = 1/2 := by
  rw [localA,model.site_q]
  norm_num [Exterior.Q,model,f,a,coordinate]

theorem vac_q : localB.q = 1/2 := by
  rw [localB,vacuum.site_q]
  exact examples.1

theorem invariants :
    localA.a = 1/216 ∧ localA.vertical = 1/108 ∧ localA.radial = -1/72 ∧
    localB.a = 1/216 ∧ localB.vertical = 1/108 ∧ localB.radial = -1/72 := by
  rw [Site.radial,localA.gamma_sq,Site.radial,localB.gamma_sq,
    Site.vertical,Site.vertical,twin_q,vac_q]
  norm_num [localA,localB,Exterior.site,model,vacuum,f,a,j,coordinate]

theorem identical (Q : Mat) : localA.experiment Q = localB.experiment Q := by
  obtain ⟨i,k,l,m,n,w⟩ := invariants
  have e : localA.matrix Q = localB.matrix Q := by
    funext t
    simp only [Site.matrix,Site.rotate,Site.spin,Site.tides,i,k,l,m,n,w]
  simp [Site.experiment,e]

def history (S : Site) (Q : Mat) (t : ℝ) := Full.sample (S.experiment Q) t

theorem same : history localA = history localB := by
  funext Q t
  rw [history,history,identical]

theorem usable (Q : Mat) (o : Q*Qᵀ = 1) :
    ∀ᶠ t in nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ),
      Full.Good (history localA Q t) ∧ history localA Q t = history localB Q t := by
  rw [same]
  simpa [history] using localB.usable Q o

theorem vacuum_area : vacuum.area = 16*π := by
  rw [Exterior.area]
  change 4*π*4 = _
  ring

theorem no_area_decoder :
    ¬∃ d : (Mat → ℝ → Snapshot) → ℝ, ∀ G : Exterior, G.Dominant →
      ∀ (x : ℝ) (w : G.p < x), d (history (G.site x w)) = G.area := by
  rintro ⟨d,h⟩
  have e : d (history localA) = model.area := h model dominant 27 outside
  have k : d (history localB) = vacuum.area := h vacuum vacuum_dominant 36 _
  rw [same,k,vacuum_area] at e
  linarith only [e,area_small,pi_pos]

end
end Theory.EventGeometry.Spherical.Twin
