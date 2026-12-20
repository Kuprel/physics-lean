import math.EventClockLocations

/-!
# A plateau forces vacuum on the entire exterior

The upper pressure inequality propagates a zero of D inward. Its
lower counterpart propagates the same zero outward, however far the
last observed orbit lies from infinity. A match of two estimates at
distinct slopes thus fixes the profile at every exterior radius.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital

namespace Exterior
variable (G : Exterior) {x y : ℝ}

theorem zero_outside (n : G.Weak) (h : G.h ≤ x) (e : G.D x = 0) (k : x ≤ y) :
    G.D y = 0 := by
  have a : G.D y / y ≤ G.D x / x := G.density_anti n h (h.trans k) k
  rw [e,zero_div,div_le_iff₀ (G.hh.trans_le (h.trans k)),zero_mul] at a
  exact le_antisymm a (n.1 y (h.trans k))

theorem zero_everywhere (n : G.Dominant) (h : G.h ≤ x) (e : G.D x = 0) (v : G.h ≤ y) :
    G.D y = 0 := by
  rcases le_total x y with a|a
  · exact G.zero_outside n.1 h e a
  · exact G.zero_inside n e v a

/-- Either every density vanishes, or the inferred area increases strictly. -/
theorem dichotomy (n : G.Dominant) :
    (∀ t ≥ G.h, G.D t = 0 ∧ G.F t = 1-√(G.h/t)) ∨
    ((∀ t ≥ G.h, 0 < G.D t) ∧ StrictMonoOn G.upper (Ioi G.p)) := by
  by_cases h : ∃ t ≥ G.h, G.D t = 0
  · obtain ⟨x,a,e⟩ := h
    left
    intro t b
    have d := G.zero_everywhere n a e b
    exact ⟨d,G.inner_vacuum n d b le_rfl⟩
  · have p : ∀ t ≥ G.h, 0 < G.D t :=
      fun t a => lt_of_le_of_ne (n.1.1 _ a) (fun k => h ⟨t,a,k.symm⟩)
    right
    refine ⟨p,?_⟩
    intro x hx y _ k
    have u : G.p < x := hx
    obtain ⟨z,hz,w⟩ := G.change_between u k
    have g := mul_pos (G.weight_pos (u.trans hz.1)) (p _ (G.hp.trans (u.trans hz.1)).le)
    rw [w,lt_div_iff₀ (sub_pos.mpr k),zero_mul] at g
    exact sub_pos.mp g

theorem vacuum_at (n : G.Dominant) (h : G.h ≤ x) (e : G.D x = 0) (v : G.h ≤ y) :
    G.D y = 0 ∧ G.T y = 0 ∧ G.F y = 1-√(G.h/y) ∧
    G.A y = √(G.h/y)/(2*y) ∧ G.J y = -3*G.A y/(2*y) := by
  have d := G.zero_everywhere n h e v
  have j := n.1.2 y v
  have k := n.2 y v
  have t : G.T y = 0 := by linarith only [d,j,k]
  have f := G.inner_vacuum n d v le_rfl
  have p := G.hh.trans_le v
  refine ⟨d,t,f,?_,?_⟩
  · rw [D,densityTerm,f] at d
    rw [eq_div_iff (by positivity)]
    linarith only [d]
  · rw [T,pressureTerm] at t
    rw [eq_div_iff (by positivity)]
    linarith only [((mul_eq_zero.mp t).resolve_left p.ne')]

end Exterior

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E}

include f in
theorem entire_exterior (n : G.Dominant) (b : slope (P j) < slope (P i))
    (e : estimate (P i) = estimate (P j)) :
    G.h = size (P i) ∧ G.p = 9*G.h/4 ∧
    ∀ y ≥ G.h, G.D y = 0 ∧ G.T y = 0 ∧ G.F y = 1-√(G.h/y) ∧
      G.A y = √(G.h/y)/(2*y) ∧ G.J y = -3*G.A y/(2*y) := by
  have k := (f.area_rigidity n b e).1
  have l : G.h = size (P i) := mul_left_cancel₀ (by positivity : 4*π ≠ 0) k
  have d := G.at_saturation n (f.outer i) (l.trans (f.size_eq i))
  exact ⟨l,d.2.1,fun _ v => G.vacuum_at n (f.inside i) d.1 v⟩

private theorem slope_from_size {u a q : ℝ} (p : 0 < u) (d : 0 < a)
    (h : u = areaLimit a q) : a = 4*(1-q)^3/(27*u) := by
  rw [eq_div_iff (by positivity)]
  rw [areaLimit,eq_div_iff (by positivity)] at h
  linarith only [h]

/-- A prediction for each additional clock, including those beyond the survey. -/
theorem every_orbit (n : G.Dominant) (b : slope (P j) < slope (P i))
    (e : estimate (P i) = estimate (P j)) (k : E) :
    slope (P k) = 4*(1-intercept (P k))^3/(27*size (P i)) ∧
    f.x k = (1-intercept (P k))/(3*slope (P k)) ∧
    f.signal k = orbiting (intercept (P k)) ∧
    Cap (f.sees k) (orbiting (intercept (P k))) := by
  obtain ⟨m,_,w⟩ := f.entire_exterior n b e
  have h : G.h = size (P k) := by
    rw [f.size_eq]
    exact (G.saturates n (f.outer k)).mpr (w _ (f.inside k)).1
  have z := f.cap_at_equality n h
  refine ⟨?_,z.1,z.2,by rw [← z.2]; exact f.observed k⟩
  have s : 0 < slope (P k) := by rw [f.slope_eq]; exact G.rising _ (f.inside k)
  rw [← m]
  exact slope_from_size G.hh s h

end Fits
end
end Theory.EventGeometry.Spherical
