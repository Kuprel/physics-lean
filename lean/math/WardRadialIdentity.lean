import math.WardRadialProfile

/-!
# The differential identity for the mixed tensor and scalar pair

Three times the spacetime Laplacian of the time-time entry equals
the spatial Laplacian of the scalar trace.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

variable {a b f g : ℝ → ℝ} {p q r s t u v w : ℝ}

theorem Law.tensor_regular (h : Law a b) : Regular (tensor a b) := by
  intro t p x
  have z := h.transverse (total_pos p x)
  have j := h.longitudinal (total_pos p x)
  constructor
  · simp only [tensor,time_total]
    exact ((j.along (1+t)).add ((z.along (1+t)).scale (‖x‖^2))).regular
  intro i
  simp only [tensor,space_total,space_norm]
  exact ((j.along (x i)).add ((on_line (‖x‖^2) (x i)).mul (z.along (x i)))).regular

theorem Law.time (h : Law a b) (p : 0 < t) (x : Vec) :
    deriv (deriv fun s => tensor a b (t+s) x) 0 =
      3*b (total t x) + 2*‖x‖^2*deriv b (total t x) +
      (6*deriv b (total t x)+4*‖x‖^2*deriv (deriv b) (total t x))*(1+t)^2 := by
  have z := h.transverse (total_pos p x)
  have j := h.longitudinal (total_pos p x)
  simp only [tensor,time_total]
  rw [((j.along (1+t)).add ((z.along (1+t)).scale (‖x‖^2))).second.deriv]
  ring

theorem Law.space (h : Law a b) (p : 0 < t) (x : Vec) (i : Fin 3) :
    deriv (deriv fun s : ℝ => tensor a b t (x+s • axis i)) 0 =
      (5*b (total t x) + 2*‖x‖^2*deriv b (total t x)) +
      (14*deriv b (total t x)+4*‖x‖^2*deriv (deriv b) (total t x))*(x i)^2 := by
  have z := h.transverse (total_pos p x)
  have j := h.longitudinal (total_pos p x)
  simp only [tensor,space_total,space_norm]
  rw [((j.along (x i)).add ((on_line (‖x‖^2) (x i)).mul (z.along (x i)))).second.deriv]
  simp only [line_zero]
  ring

theorem Law.spatial_trace (h : Law a b) (p : 0 < t) (x : Vec) (i : Fin 3) :
    deriv (deriv fun s : ℝ => scalar a b t (x+s • axis i)) 0 =
      (18*b (total t x)+6*total t x*deriv b (total t x)) +
      (48*deriv b (total t x)+12*total t x*deriv (deriv b) (total t x))*(x i)^2 := by
  simp only [scalar,space_total]
  rw [((h.traced (total_pos p x)).along (x i)).second.deriv]
  ring

theorem sum_affine (u v : ℝ) (x : Vec) :
    ∑ i : Fin 3, (u + v*(x i)^2) = 3*u + v*‖x‖^2 := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,coord_sq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem Law.identity (h : Law a b) (p : 0 < t) (x : Vec) :
    3*laplacian (tensor a b) t x =
    laplacian (scalar a b) t x - deriv (deriv fun s => scalar a b (t+s) x) 0 := by
  simp only [laplacian,h.time p x,h.space p x,h.spatial_trace p x,sum_affine]
  unfold total
  ring

end
end Theory.WardRadial
