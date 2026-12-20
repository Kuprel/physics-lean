import math.EventFlashClock
import math.EventCapUnique
import math.EventNormalInference

/-!
# Combining a local quantum measurement with light from a single flash

Two aligned transition probabilities predict the difference of the
two limiting arrival frequencies. A complete usable table and just
the longer limiting gap give the distant optical peak. Neither
statement needs any of the energy inequalities or an input radius.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology Orbital JacobiEvolution.Coupled

def fromLong (p : Snapshot) (C : ℝ) := (√(slope p)+2*π*√(intercept p)/C)^2
def lightSize (p : Snapshot) (C : ℝ) := 4/(27*fromLong p C)

namespace Flash
variable {G : Exterior} (F : Flash G) {Q : Mat} {t d C D S : ℝ} {p : Snapshot}

def accepts (p : Snapshot) := Full.Good p ∧ ∃ t, Seen p F.orbit t

theorem readings (h : F.accepts p) :
    slope p = G.A F.x ∧ intercept p = G.Q F.x ∧ upright p = F.orbit.vertical := by
  obtain ⟨g,t,k⟩ := h
  have z := k.line g
  exact ⟨z.1,z.2.2.trans (G.site_q _),z.2.1⟩

theorem measured (h : d ∈ Icc 0 (2*π))
    (a : Tendsto (F.withMotion d) atTop (𝓝 C))
    (b : Tendsto (F.against d) atTop (𝓝 D)) (c : Cap (G.Pass F.x F.orbit.rider) S) :
    orbitSize C D S = F.x ∧ split C D = √F.orbit.vertical ∧
      optical C D = √(G.A G.p)/F.clock := by
  obtain ⟨l,r⟩ := F.delays h
  rw [tendsto_nhds_unique a l.2.2,tendsto_nhds_unique b r.2.2,c.unique F.silhouette]
  exact ⟨F.radius,F.separated⟩

theorem two_probabilities (o : Normal.Aligned Q) (t : ℝ) :
    let p := Full.sample (F.orbit.experiment Q) t
    let x := Normal.zero p
    let y := Normal.shift p
    Normal.response x y ≠ 0 →
      split F.longer F.shorter = √(Normal.tide x y) := by
  intro p x y h
  rw [(Normal.PairLaw.recover (Normal.law _ o t) h).1]
  exact F.separated.1

theorem pair_test (o : Normal.Aligned Q)
    (a : Normal.zero (Full.sample (F.orbit.experiment Q) t) = Normal.common)
    (b : Normal.shift (Full.sample (F.orbit.experiment Q) t) = Normal.common) :
    1/F.shorter - 1/F.longer = √(1/486 : ℝ)/π ∧
    Normal.target (Full.sample (F.orbit.experiment Q) t) = Normal.reserve := by
  obtain ⟨k,_,e⟩ := Normal.exact_pair (Normal.law _ o t) a b
  rw [eq_div_iff pi_pos.ne',mul_comm,← split,F.separated.1,k]
  exact ⟨rfl,e⟩

theorem peak_from_long (h : F.accepts p) : fromLong p F.longer = G.A G.p := by
  obtain ⟨a,q,_⟩ := F.readings h
  have w := F.clock_pos
  have z := sub_pos.mpr F.slower
  rw [fromLong,a,q]
  change (F.ω+2*π*F.clock/F.longer)^2 = _
  rw [show F.ω+2*π*F.clock/F.longer = √(G.A G.p) by
    rw [longer]
    field_simp
    ring]
  exact sq_sqrt (G.rising _ G.hp.le).le

theorem bracketing (n : G.Nonnegative) (h : F.accepts p) :
    G.h ≤ lightSize p F.longer ∧ lightSize p F.longer ≤ size p := by
  obtain ⟨a,q,_⟩ := F.readings h
  rw [size,a,q,lightSize,F.peak_from_long h]
  exact G.peak_bounds n F.above

theorem saturation (n : G.Dominant) (h : F.accepts p) :
    lightSize p F.longer = size p ↔ G.D G.h = 0 := by
  obtain ⟨a,q,_⟩ := F.readings h
  rw [lightSize,F.peak_from_long h,size,a,q]
  constructor
  · intro e
    rcases G.dichotomy n with v|v
    · exact (v _ le_rfl).1
    obtain ⟨y,u,w⟩ := exists_between F.above
    exact False.elim ((lt_of_le_of_lt (G.peak_bounds n.1.1 u).2
      (v.2 u F.above w)).ne e)
  · intro b
    have z := G.zero_everywhere n le_rfl b (G.hp.trans F.above).le
    have e := (G.saturates n F.above).mpr z
    rw [(G.at_saturation n F.above e).2.2,← e]
    have l := G.hh
    field_simp

theorem vacuum (n : G.Dominant) (h : F.accepts p) (e : lightSize p F.longer = size p) :
    G.area = estimate p ∧ ∀ x ≥ G.h, G.F x = 1-√(G.h/x) := by
  obtain ⟨a,q,_⟩ := F.readings h
  have k := (F.saturation n h).mp e
  have l := (G.saturates n F.above).mpr
    (G.zero_everywhere n le_rfl k (G.hp.trans F.above).le)
  exact ⟨by rw [Exterior.area,estimate,a,q,l],fun _ v =>
    (G.vacuum_at n le_rfl k v).2.2.1⟩

end Flash
end
end Theory.EventGeometry.Spherical.Optics
