import math.EventRadialSky
import math.EventRadialRealization
import math.EventFlashTest

/-!
# Reading both metric coefficients at one orbit

Use a working clock table, one limiting arrival interval and the
squared sine of the angular radius. The other interval is predicted.
The static time coordinate is normalized at the photon sphere by
taking its angular speed as one. Its original unit is unobservable.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics Filter Topology JacobiEvolution.Coupled

structure Record where
  table : Snapshot
  gap : ℝ
  opening : ℝ

namespace Record
variable (R : Record)

def opposite := (1/R.gap + √(upright R.table)/π)⁻¹
def x := orbitSize R.gap R.opposite R.opening
def weightedPeak := fromLong R.table R.gap
def inverseRadial := intercept R.table + R.x*slope R.table
def temporal := R.inverseRadial/R.weightedPeak
def derivative := slope R.table/R.weightedPeak

end Record

variable {G : Exterior}

structure Match (R : Record) (U : Factor G) (F : Flash G) : Prop where
  small : U.small F
  good : Full.Good R.table
  seen : ∃ t : ℝ, Seen R.table (U.site F small) t
  incoming : ∃ δ ∈ Icc (0:ℝ) (2*π), Tendsto (U.withMotion F δ) atTop (𝓝 R.gap)
  cap : Cap (U.receives F.x (U.site F small).rider) R.opening

namespace Match
variable {R : Record} {U : Factor G} {F : Flash G} (h : Match R U F)
include h

theorem readings :
    slope R.table = U.D F.o * G.A F.x ∧
    intercept R.table = U.D F.o * G.Q F.x ∧ upright R.table = F.orbit.vertical := by
  obtain ⟨_,b⟩ := h.seen
  obtain ⟨l,j,k⟩ := b.line h.good
  rw [U.scaled,Flash.orbit,G.site_q] at k
  exact ⟨l,k,j.trans (U.vertical F h.small)⟩

theorem longer : R.gap = F.longer := by
  obtain ⟨δ,p,l⟩ := h.incoming
  exact tendsto_nhds_unique l (U.delays F p).1.2.2

theorem opposite : R.opposite = F.shorter := by
  have e := F.separated.1
  rw [split] at e
  rw [Record.opposite,h.longer,h.readings.2.2,← e,mul_div_cancel_left₀ _ pi_pos.ne']
  rw [add_sub_cancel,one_div,inv_inv]

theorem predict {δ : ℝ} (p : δ ∈ Icc 0 (2*π)) :
    Spacing (U.against F δ) R.opposite := by
  rw [h.opposite]; exact (U.delays F p).2

theorem location : R.x = F.x := by
  rw [Record.x,h.longer,h.opposite,h.cap.unique (U.silhouette F h.small)]
  exact F.radius

theorem scale : R.weightedPeak = U.D F.o * G.A G.p := by
  have a := sub_pos.mpr F.slower
  have m := F.clock_pos
  have n := U.at_receiver F
  rw [Record.weightedPeak,fromLong,h.longer,h.readings.1,h.readings.2.1,
    sqrt_mul n.le,sqrt_mul n.le]
  change (√(U.D F.o)*F.ω + 2*π*(√(U.D F.o)*F.clock)/F.longer)^2 = _
  rw [show √(U.D F.o)*F.ω + 2*π*(√(U.D F.o)*F.clock)/F.longer =
      √(U.D F.o)*√(G.A G.p) by rw [Flash.longer]; field_simp; ring]
  rw [mul_pow,sq_sqrt n.le,sq_sqrt (G.rising _ G.hp.le).le]

theorem radial : R.inverseRadial = U.D F.o * G.F F.x := by
  rw [Record.inverseRadial,h.location,h.readings.1,h.readings.2.1,Exterior.Q]
  ring

theorem temporal : R.temporal = G.F F.x / G.A G.p := by
  rw [Record.temporal,h.radial,h.scale,mul_div_mul_left _ _ (U.at_receiver F).ne']

theorem slope_eq : R.derivative = G.A F.x / G.A G.p := by
  rw [Record.derivative,h.readings.1,h.scale,mul_div_mul_left _ _ (U.at_receiver F).ne']

theorem reconstruction :
    R.x = F.o^2 ∧ R.inverseRadial = U.D F.o * G.F (F.o^2) ∧
    R.temporal = G.F (F.o^2)/G.A G.p ∧ R.derivative = G.A (F.o^2)/G.A G.p ∧
    ∀ δ ∈ Icc (0:ℝ) (2*π), Spacing (U.against F δ) R.opposite :=
  ⟨h.location,h.radial,h.temporal,h.slope_eq,fun _ p => h.predict p⟩

end Match
end
end Theory.EventGeometry.Spherical.Radial
