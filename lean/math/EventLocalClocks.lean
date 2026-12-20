import math.EventRadialMass
import math.EventLabelRadius

/-!
# One free clock at each of a dense set of unknown orbits

The tables need no light signals, elapsed times or angular data.
The label and its logarithmic radial derivative both follow from
the three tidal eigenvalues. There is no input equation of state.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics JacobiEvolution.Coupled Matrix

def tag (p : Snapshot) := intercept p / slope p
def falling (p : Snapshot) :=
  -(Solver.large (Solver.omega p) (Solver.force p) + slope p)
def variation (p : Snapshot) := tag p * (slope p - falling p) / (2*slope p)

variable {I : Type*} {G : Exterior} {U : Factor G} {P : I → Snapshot}

def room (U : Factor G) (x : ℝ) := U.D (√x) * G.Q x < 1

theorem below {x : ℝ} (b : G.p < x) : √G.h < √x :=
  sqrt_lt_sqrt G.hh.le (G.hp.trans b)

theorem fits (n : U.Dominant) {x : ℝ} (b : G.p < x) : room U x := by
  have z := below b
  have h := U.inverse_lt n z
  rw [sq_sqrt (G.p_pos.trans b).le] at h
  apply lt_trans _ h
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (mul_pos (G.p_pos.trans b)
    (G.rising _ (G.hp.trans b).le))) (U.pos _ z)

def lab (U : Factor G) (x : ℝ) (b : G.p < x) (h : room U x) :=
  scale (G.site x b) (U.D (√x)) (U.pos _ (below b)) (by rw [G.site_q]; exact h)

theorem lab_q {x : ℝ} (b : G.p < x) (h : room U x) :
    (lab U x b h).q = U.D (√x)*G.Q x := by
  rw [← G.site_q b]
  simp only [lab,scale,Site.q]; ring

theorem lab_at (U : Factor G) (F : Flash G) (h : U.small F) :
    ∃ k : room U F.x, lab U F.x F.above k = U.site F h := by
  have v : √F.x = F.o := sqrt_sq (radial_pos (F.inner.trans F.span)).le
  have e := h
  rw [Factor.small,Flash.orbit,G.site_q] at e
  refine ⟨by unfold room; rwa [v],?_⟩
  simp only [lab,Factor.site,Flash.orbit,scale,v]

structure Survey (P : I → Snapshot) {G : Exterior} (U : Factor G) where
  x : I → ℝ
  outer : ∀ i, G.p < x i
  small : ∀ i, room U (x i)
  good : ∀ i, Full.Good (P i)
  seen : ∀ i, ∃ t, Seen (P i) (lab U (x i) (outer i) (small i)) t
  dense : ∀ a b, G.p ≤ a → a < b → ∃ i, x i ∈ Ioo a b

namespace Survey
variable (f : Survey P U)

def S (i : I) := lab U (f.x i) (f.outer i) (f.small i)

theorem clock (i : I) {t : ℝ} (e : Seen (P i) (f.S i) t) :
    Solver.elapsed (P i) = t := e.elapsed_eq (f.good i)

theorem local_data (i : I) :
    slope (P i) = (f.S i).a ∧ intercept (P i) = (f.S i).q ∧
      falling (P i) = (f.S i).radial := by
  obtain ⟨t,v⟩ := f.seen i
  have g := f.good i
  obtain ⟨a,_,q⟩ := v.line g
  refine ⟨a,q,?_⟩
  obtain ⟨Q,o,e⟩ := v
  obtain ⟨w,k⟩ := Seen.recovered g o e
  rw [falling,w,k,Solver.large_change o,Site.large_eq,a]
  unfold S
  ring

theorem values (i : I) :
    slope (P i) = U.D (√(f.x i)) * G.A (f.x i) ∧
    intercept (P i) = U.D (√(f.x i)) * G.Q (f.x i) :=
  ⟨(f.local_data i).1,(f.local_data i).2.1.trans (lab_q _ _)⟩

theorem label (i : I) : tag (P i) = G.label (f.x i) := by
  obtain ⟨a,q⟩ := f.values i
  rw [tag,a,q,G.label_eq (f.outer i).le,mul_div_mul_left _ _ (U.pos _ (below (f.outer i))).ne']

include f in
theorem rate (i : I) : variation (P i) = G.speed (tag (P i)) := by
  have v := f.outer i
  have m := U.pos _ (below v)
  have a := G.rising _ (G.hp.trans v).le
  have q := G.intercept_pos v
  rw [variation,f.label,G.speed_at v,G.label_eq v.le,(f.local_data i).2.2,
    Site.radial,Site.gamma_sq,(f.values i).1]
  unfold S
  rw [lab_q]
  simp only [lab,scale,Exterior.site,Exterior.gradient]
  field_simp
  ring

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Clocks
