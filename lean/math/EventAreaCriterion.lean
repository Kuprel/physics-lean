import math.EventHiddenArea
import math.EventThirdClock

/-!
# Exactly when is the horizon area determined?

Assume the survey has at least one fit with dominant energy and
contains two different slopes. The data determine the area exactly
if and only if the two area estimates coincide. Otherwise even
knowing the entire optical exterior leaves an open interval of
possible areas arbitrarily close to the true one.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Set

variable {E : Type*} {P : E → Snapshot} {G : Exterior}

/-- Only the calibrated, untimed tables are held fixed. -/
def Identifies (P : E → Snapshot) :=
  ∀ (U V : Exterior), U.Dominant → V.Dominant → Fits P U → Fits P V → U.area = V.area

/-- Hold even the complete profile above the photon sphere fixed. -/
def FixedOutside (G : Exterior) :=
  ∀ H : Exterior, H.Dominant → Shared G H → H.area = G.area

namespace Fits
variable (f : Fits P G) {i j : E}

include f in
theorem positive_if_unequal (n : G.Dominant) (e : estimate (P i) ≠ estimate (P j)) :
    ∀ x ≥ G.h, 0 < G.D x := by
  rcases G.dichotomy n with h|h
  · have w (m : E) : estimate (P m) = G.area := by
      rw [f.estimate_eq,Exterior.area,Exterior.upper,
        ← (G.saturates n (f.outer m)).mpr (h _ (f.inside m)).1]
    exact (e ((w i).trans (w j).symm)).elim
  · exact h.1

theorem alternatives (n : G.Dominant) (e : estimate (P i) ≠ estimate (P j))
    {ε : ℝ} (p : 0 < ε) :
    ∃ l u : ℝ, l < u ∧ ∀ x ∈ Ioo l u, |x-G.h| < ε ∧
      ∃ (H : Exterior) (g : Fits P H), H.area = 4*π*x ∧ H.Dominant ∧ Shared G H ∧
        g.x = f.x ∧ g.signal = f.signal ∧ g.sees = f.sees ∧
        (g.Dense ↔ f.Dense) ∧ (ContinuousOn G.J (Ici G.h) → ContinuousOn H.J (Ici H.h)) := by
  have k := f.positive_if_unequal n e G.h le_rfl
  obtain ⟨l,u,b,r⟩ := G.hidden_interval n k p
  refine ⟨l,u,b,?_⟩
  intro x hx
  obtain ⟨v,H,a,d,s,y⟩ := r x hx
  obtain ⟨m,q,c,j⟩ := s.unchanged f
  exact ⟨v,H,s.copy f,by rw [Exterior.area,a],d,s,m,q,c,j,y⟩

include f in
theorem outside_iff (n : G.Dominant) (v : slope (P j) < slope (P i)) :
    FixedOutside G ↔ estimate (P i) = estimate (P j) := by
  constructor
  · intro k
    by_contra e
    obtain ⟨H,d,s,r,_⟩ := G.different_area n (f.positive_if_unequal n e G.h le_rfl)
    exact r (k H d s)
  · intro e H d s
    exact ((s.copy f).area_rigidity d v e).1.trans (f.area_rigidity n v e).1.symm

include f in
theorem area_iff (n : G.Dominant) (v : slope (P j) < slope (P i)) :
    Identifies P ↔ estimate (P i) = estimate (P j) := by
  constructor
  · intro k
    exact (f.outside_iff n v).mp (fun H d s => k H G d n (s.copy f) f)
  · intro e _ _ a b g h
    exact (g.area_rigidity a v e).1.trans (h.area_rigidity b v e).1.symm

include f in
theorem with_light_iff (n : G.Dominant) (v : slope (P j) < slope (P i)) :
    (∀ (H : Exterior) (g : Fits P H), H.Dominant → g.x = f.x →
      g.signal = f.signal → g.sees = f.sees → H.area = G.area) ↔ Identifies P := by
  constructor
  · intro k
    rw [f.area_iff n v,← f.outside_iff n v]
    intro H d s
    obtain ⟨a,b,c,_⟩ := s.unchanged f
    exact k _ _ d a b c
  · exact fun k H g d _ _ _ => k H G d n g f

include f in
theorem complete_test (n : G.Dominant) (v : slope (P j) < slope (P i)) :
    (Identifies P ∧ estimate (P i) = estimate (P j) ∧
      G.area = estimate (P i) ∧ G.p = 9*G.h/4 ∧
      ∀ y ≥ G.h, G.D y = 0 ∧ G.T y = 0 ∧ G.F y = 1-√(G.h/y)) ∨
    (¬Identifies P ∧ estimate (P i) < estimate (P j) ∧
      (∀ y ≥ G.h, 0 < G.D y) ∧ ¬FixedOutside G) := by
  rcases (f.area_order n.1.1 v).eq_or_lt with h|h
  · obtain ⟨_,w,z⟩ := f.entire_exterior n v h
    exact Or.inl ⟨(f.area_iff n v).mpr h,h,(f.area_rigidity n v h).1,w,
      fun y b => ⟨(z y b).1,(z y b).2.1,(z y b).2.2.1⟩⟩
  · exact Or.inr ⟨mt (f.area_iff n v).mp h.ne,h,f.positive_if_unequal n h.ne,
      mt (f.outside_iff n v).mp h.ne⟩

end Fits
end
end Theory.EventGeometry.Spherical
