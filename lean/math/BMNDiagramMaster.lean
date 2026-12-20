import math.BMNDiagramBoundary

/-!
# The finite master always has coefficient two in the cubic term
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open BES Filter Topology

variable {M : ℝ → ℝ} {m r : ℝ}

theorem finite_cubic (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) :
    Cubic (fun e => 4*e*(1+e)*(e^2*M e)) 0 0 0 (4*m) := by
  have k := ((regulator.const_add 1).const_mul 4).mul hm
  rw [add_zero,mul_one] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have a : 0 < e := he
  field_simp
  ring

def leading (r : ℝ) := (r+4)/(2*(r+2)*(r+3))

def regular (r : ℝ) :=
  (r^3+5*r^2+3*r-7)*leading r -
    (r^3+14*r^2+47*r+44)/((r+2)*(r+3))*zetaSum 3

/-- The term 2m cancels on subtracting any two members of the family
whose finite master functions have the same limiting value. -/
theorem graph_cubic (h : 0 ≤ r) (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) :
    Cubic (graph r M) (leading r) ((r+1)*leading r)
      ((r^2+3*r+1)*leading r) (regular r+2*m) := by
  have s := slope 1 (3+r)
  have a := ((s.times (first_cubic h)).plus
    ((Cubic.variable_eq.scale 4).times (second_cubic h))).plus (finite_cubic hm)
  have u : Cubic (fun e => 1+e) 1 1 0 0 := by simpa only [one_mul] using affine 1 1
  unfold graph reduced
  apply a.divide ((u.scale 2).times s) (by norm_num)
  all_goals simp only [regular,leading]
  all_goals field_simp; ring

theorem graph_zero (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) :
    Cubic (graph 0 M) (1/3) (1/3) (1/3) (-7/3-22/3*zetaSum 3+2*m) := by
  apply (graph_cubic (r := 0) le_rfl hm).coeffs
  all_goals simp only [regular,leading]; ring

theorem graph_one (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) :
    Cubic (graph 1 M) (5/24) (5/12) (25/24) (5/12-53/6*zetaSum 3+2*m) := by
  apply (graph_cubic zero_le_one hm).coeffs
  all_goals simp only [regular,leading]; ring

end
end Theory.PlaneWave.Diagram
