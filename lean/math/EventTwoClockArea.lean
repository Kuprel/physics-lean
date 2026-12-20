import math.EventSphericalSize
import math.EventSphericalSurvey

/-!
# Two clocks identify the inner area under a pressure bound

Each clock gives an upper estimate from its slope and intercept.
With nonnegative energy density the estimate is nondecreasing
outwards. Equality at two different slopes forces the density to
vanish somewhere between the two orbits. An upper bound on the
angular pressure then propagates that zero to the inner boundary.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital

def estimate (p : Snapshot) := 4*π*areaLimit (slope p) (intercept p)

namespace Exterior
variable (G : Exterior) {x y : ℝ}

def upper (x : ℝ) := areaLimit (G.A x) (G.Q x)

def weight (x : ℝ) := 4*(1-G.Q x)^2*(-G.J x)/(27*G.A x^2)

theorem weight_pos (b : G.p < x) : 0 < G.weight x :=
  div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr (G.intercept_lt b))))
    (neg_pos.mpr (G.falling _ (G.hp.trans b).le)))
    (mul_pos (by norm_num) (sq_pos_of_pos (G.rising _ (G.hp.trans b).le)))

theorem intercept_deriv (b : G.h ≤ x) : HasDerivAt G.Q (-x*G.J x) x := by
  apply ((G.first x b).sub ((hasDerivAt_id' x).mul (G.second x b))).congr_deriv
  ring

theorem upper_deriv (b : G.h ≤ x) :
    HasDerivAt G.upper (G.weight x * G.D x) x := by
  have p := G.rising x b
  have n := (((G.intercept_deriv b).const_sub 1).pow 3).const_mul 4
  have d := (G.second x b).const_mul 27
  apply (n.div d (show 27*G.A x ≠ 0 by positivity)).congr_deriv
  simp only [Pi.pow_apply,weight,D,densityTerm,Q]
  field_simp
  ring

theorem change_between (a : G.p < x) (b : x < y) :
    ∃ u ∈ Ioo x y, G.weight u * G.D u = (G.upper y - G.upper x)/(y-x) := by
  exact exists_hasDerivAt_eq_slope G.upper (fun u => G.weight u * G.D u) b
    (fun _ h => (G.upper_deriv ((G.hp.trans a).le.trans h.1)).continuousAt.continuousWithinAt)
    (fun _ h => G.upper_deriv ((G.hp.trans a).le.trans h.1.le))

theorem upper_mono (n : G.Nonnegative) (a : G.p < x) (b : x ≤ y) : G.upper x ≤ G.upper y := by
  rcases b.eq_or_lt with rfl|k
  · exact le_rfl
  obtain ⟨u,h,e⟩ := G.change_between a k
  have m := mul_nonneg (G.weight_pos (a.trans h.1)).le (n u (G.hp.trans (a.trans h.1)).le)
  rw [e,le_div_iff₀ (sub_pos.mpr k),zero_mul] at m
  exact sub_nonneg.mp m

theorem two_orbits (n : G.Dominant) (a : G.p < x) (b : x < y) (e : G.upper x = G.upper y) :
    G.h = G.upper x ∧ ∀ v ∈ Icc G.h x, G.D v = 0 := by
  obtain ⟨u,h,k⟩ := G.change_between a b
  rw [e,sub_self,zero_div] at k
  have z := (mul_eq_zero.mp k).resolve_left (G.weight_pos (a.trans h.1)).ne'
  have w : ∀ v ∈ Icc G.h x, G.D v = 0 :=
    fun v hv => G.zero_inside n z hv.1 (hv.2.trans h.1.le)
  exact ⟨(G.saturates n a).mpr (w x ⟨(G.hp.trans a).le,le_rfl⟩),w⟩

end Exterior

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E}

theorem estimate_eq (i : E) : estimate (P i) = 4*π*G.upper (f.x i) := by
  rw [estimate,f.slope_eq,f.intercept_eq,Exterior.upper]

include f in
theorem area_upper (n : G.Nonnegative) (i : E) : G.area ≤ estimate (P i) := by
  rw [Exterior.area,f.estimate_eq]
  exact mul_le_mul_of_nonneg_left (G.bound n (f.outer i)) (by positivity)

include f in
theorem area_order (n : G.Nonnegative) (b : slope (P j) < slope (P i)) :
    estimate (P i) ≤ estimate (P j) := by
  rw [f.estimate_eq,f.estimate_eq]
  exact mul_le_mul_of_nonneg_left (G.upper_mono n (f.outer i) (f.order.mp b).le) (by positivity)

theorem area_rigidity (n : G.Dominant) (b : slope (P j) < slope (P i))
    (e : estimate (P i) = estimate (P j)) :
    G.area = estimate (P i) ∧ ∀ v ∈ Icc G.h (f.x i), G.D v = 0 := by
  rw [f.estimate_eq,f.estimate_eq] at e
  have k := G.two_orbits n (f.outer i) (f.order.mp b)
    (mul_left_cancel₀ (by positivity : 4*π ≠ 0) e)
  exact ⟨by rw [Exterior.area,k.1,f.estimate_eq],k.2⟩

include f in
theorem example_area (n : G.Dominant)
    (a : slope (P i) = 1/216) (q : intercept (P i) = 1/2)
    (b : slope (P j) = 1/1728) (z : intercept (P j) = 3/4) :
    G.area = 16*π := by
  have u : estimate (P i) = 16*π := by rw [estimate,areaLimit,a,q]; ring
  have v : estimate (P j) = 16*π := by rw [estimate,areaLimit,b,z]; ring
  exact (f.area_rigidity n (by rw [a,b]; norm_num) (u.trans v.symm)).1.trans u

end Fits
end
end Theory.EventGeometry.Spherical
