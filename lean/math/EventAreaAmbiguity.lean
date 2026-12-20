import math.EventInnerSource
import math.EventTwoClockArea

/-!
# All exterior clocks and angular thresholds can miss an area difference

For a continuum of admissible inner radii, every exterior orbit agrees
with the same vacuum experiment at every duration and orientation.
The full set of passing directions agrees for every observer as well.
The weak energy inequalities alone therefore cannot give the rigidity
conclusion of the two-clock theorem.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set JacobiEvolution.Coupled

theorem Exterior.pass_iff (G : Exterior) {x : ℝ} (b : G.p < x)
    (O : Observer) (d : Sky) :
    G.Pass x O d ↔ 0 ≤ d.x ∧
      x*(d.h^2+(O.Y d)^2)*G.A G.p ≤ G.F x * (O.T d)^2 := by
  apply and_congr_right
  intro _
  constructor
  · intro k
    obtain ⟨v,e⟩ := k G.p ⟨G.hp.le,b.le⟩
    rw [G.photon,mul_div_cancel_left₀ _ G.p_pos.ne'] at e
    exact e ▸ le_add_of_nonneg_left (sq_nonneg v)
  · intro g y hy
    have u := G.p_pos.trans b
    have k := (mul_le_mul_of_nonneg_left (G.optical_maximum hy.1).1
      (show 0 ≤ x*(d.h^2+(O.Y d)^2) by positivity)).trans g
    exact ⟨_,by rw [sq_sqrt (sub_nonneg.mpr k),sub_add_cancel]⟩

theorem vacuum_dominant : vacuum.Dominant := by
  have zero (x : ℝ) (h : vacuum.h ≤ x) : vacuum.D x = 0 ∧ vacuum.T x = 0 := by
    have u := vacuum.hh.trans_le h
    have v := sqrt_pos.mpr u
    simp only [Exterior.D,Exterior.T,densityTerm,pressureTerm,vacuum]
    constructor <;> field_simp <;> ring
  exact ⟨⟨fun x h => (zero x h).1.ge,fun x h => by rw [(zero x h).1,(zero x h).2,add_zero]⟩,
    fun x h => by rw [(zero x h).1,(zero x h).2]⟩

namespace Layer
variable {r x : ℝ} (a : Allowed r)

theorem same_site (h : 9 < x) :
    (profile r a).site x h = vacuum.site x h := by
  simp [Exterior.site,profile,lapse,slope,bend,outer h.le,vacuum]

theorem all_times (h : 9 < x) (Q : Mat) (t : ℝ) :
    Full.sample (((profile r a).site x h).experiment Q) t =
    Full.sample ((vacuum.site x h).experiment Q) t := by
  rw [same_site a h]

theorem all_directions (h : 9 < x) (O : Observer) :
    (profile r a).Pass x O = vacuum.Pass x O := by
  funext d
  apply propext
  rw [(profile r a).pass_iff h,vacuum.pass_iff h]
  simp [profile,lapse,slope,outer h.le,outer (le_refl (9:ℝ)),vacuum]

variable {E : Type*} {P : E → Snapshot}

def copy (f : Fits P vacuum) : Fits P (profile r a) where
  x := f.x
  outer := f.outer
  good := f.good
  seen i := by rw [same_site a (f.outer i)]; exact f.seen i

theorem same_sky (f : Fits P vacuum) (i : E) :
    (copy a f).sees i = f.sees i := by
  change (profile r a).Pass (f.x i) ((profile r a).site (f.x i) (f.outer i)).rider =
    vacuum.Pass (f.x i) (vacuum.site (f.x i) (f.outer i)).rider
  rw [same_site a (f.outer i),all_directions a (f.outer i)]

theorem same_signal (f : Fits P vacuum) (i : E) :
    (copy a f).signal i = f.signal i := by
  simp [Fits.signal,copy,profile,slope,outer (le_refl (9:ℝ)),vacuum]

theorem ambiguity :
    ∃ (P : Ioi vacuum.p → Snapshot) (f : Fits P vacuum), f.Dense ∧
      vacuum.area = 16*π ∧ vacuum.Dominant ∧
      ∀ r ∈ Icc (39/20:ℝ) 2, ∃ (G : Exterior) (g : Fits P G),
        G.Weak ∧ g.Dense ∧ G.area = 4*π*r^2 ∧ g.x = f.x ∧
        (∀ i, g.sees i = f.sees i ∧ g.signal i = f.signal i) ∧
        (r < 2 → ¬G.Dominant) := by
  obtain ⟨P,f,b,_⟩ := vacuum.survey
  refine ⟨P,f,b,by rw [Exterior.area]; change 4*π*4 = _; ring,vacuum_dominant,?_⟩
  intro r h
  have w : Allowed r := ⟨h.1,h.2⟩
  exact ⟨profile r w,copy w f,weak w,b,rfl,rfl,
    fun i => ⟨same_sky w f i,same_signal w f i⟩,not_dominant w⟩

end Layer
end
end Theory.EventGeometry.Spherical
