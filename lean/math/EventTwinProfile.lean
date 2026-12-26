import Mathlib
import math.Irreducible

/-!
# A second exterior with the same single circular experiment

Use the dimensionless radius u = √(x/27). This profile tends to
one at infinity. Its first two derivatives below are taken with
respect to squared areal radius x.
-/

namespace Theory.EventGeometry.Spherical.Twin
noncomputable section
open Real Set

def coordinate (x : ℝ) := √(x/27)
def f (u : ℝ) := 1 - (19/u + 125*u/(u+4)^2)/64
def a (u : ℝ) := (19/u^3 + 125*(u-4)/(u*(u+4)^3))/(64*54)
def j (u : ℝ) := (-57/u^5 + 125*(-3*u^2+16*u+16)/(u^3*(u+4)^4))/(64*54^2)

theorem coordinate_pos {x : ℝ} (h : 0 < x) : 0 < coordinate x := by
  unfold coordinate
  positivity

theorem coordinate_at {u : ℝ} (h : 0 ≤ u) : coordinate (27*u^2) = u := by
  rw [coordinate,mul_div_cancel_left₀ _ (by norm_num),sqrt_sq h]

theorem parameter {x : ℝ} (h : 0 < x) : 27 * coordinate x ^ 2 = x := by
  rw [coordinate,sq_sqrt (by positivity)]
  ring

theorem dcoord {x : ℝ} (h : 0 < x) : HasDerivAt coordinate (1/(54*coordinate x)) x := by
  apply (((hasDerivAt_id' x).div_const 27).sqrt (show x/27 ≠ 0 by positivity)).congr_deriv
  unfold coordinate
  field_simp
  ring

theorem first_param {u : ℝ} (h : 0 < u) : HasDerivAt f (54*u*a u) u := by
  have d := hasDerivAt_id' u
  have c := (hasDerivAt_const u (19:ℝ)).div d h.ne'
  have b := (d.const_mul 125).div ((d.add_const 4).pow 2) (show (u+4)^2 ≠ 0 by positivity)
  apply (((c.add b).div_const 64).const_sub 1).congr_deriv
  norm_num [a]
  field_simp
  ring

theorem second_param {u : ℝ} (h : 0 < u) : HasDerivAt a (54*u*j u) u := by
  have d := hasDerivAt_id' u
  have c := (hasDerivAt_const u (19:ℝ)).div (d.pow 3) (show u^3 ≠ 0 by positivity)
  have b := ((d.sub_const 4).const_mul 125).div (d.mul ((d.add_const 4).pow 3))
    (show u*(u+4)^3 ≠ 0 by positivity)
  apply ((c.add b).div_const (64*54)).congr_deriv
  norm_num [j]
  field_simp
  ring

theorem first {x : ℝ} (h : 0 < x) : HasDerivAt (f ∘ coordinate) (a (coordinate x)) x := by
  have p := coordinate_pos h
  apply ((first_param p).comp (h:=coordinate) x (dcoord h)).congr_deriv
  field_simp

theorem second {x : ℝ} (h : 0 < x) : HasDerivAt (a ∘ coordinate) (j (coordinate x)) x := by
  have p := coordinate_pos h
  apply ((second_param p).comp (h:=coordinate) x (dcoord h)).congr_deriv
  field_simp

theorem rising {u : ℝ} (p : 0 < u) : 0 < a u := by
  have q : 0 < 144*(u-1)^2+16*u+768 := by positivity
  unfold a
  field_simp
  linarith only [mul_pos p q]

theorem falling {u : ℝ} (p : 0 < u) : j u < 0 := by
  have q : 0 < 432*(u-2)^2+640*u+1744 := by positivity
  unfold j
  field_simp
  linarith only [mul_pos (sq_pos_of_pos p) q,p]

theorem bounded {u : ℝ} (p : 0 < u) : f u ≤ 1 := sub_le_self _ (by positivity)

theorem inner_root : ∃ u ∈ Ioo (1/4:ℝ) (1/3), f u = 0 := by
  have c : ContinuousOn f (Icc (1/4:ℝ) (1/3)) :=
    fun _ h => (first_param (lt_of_lt_of_le (by norm_num) h.1)).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo (by norm_num) c (show 0 ∈ Ioo (f (1/4)) (f (1/3)) by
    norm_num [f])

theorem photon_root : ∃ u ∈ Ioo (1/3:ℝ) (1/2), f u = 27*u^2*a u := by
  let v (u : ℝ) := f u - 27*u^2*a u
  have c : ContinuousOn v (Icc (1/3:ℝ) (1/2)) := by
    intro x h
    have p : 0 < x := lt_of_lt_of_le (by norm_num) h.1
    have j₁ := (first_param p).continuousAt
    have j₂ := (second_param p).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold v
    fun_prop
  obtain ⟨u,h,k⟩ := intermediate_value_Ioo (by norm_num) c
    (show 0 ∈ Ioo (v (1/3)) (v (1/2)) by norm_num [v,f,a])
  exact ⟨u,h,sub_eq_zero.mp k⟩

end
end Theory.EventGeometry.Spherical.Twin
