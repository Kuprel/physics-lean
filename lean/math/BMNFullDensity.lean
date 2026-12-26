import math.BMNFullBasis

/-!
# The total spectral weight of the two endpoints
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Matrix Comparison Real Finset
variable {J : ℕ}

theorem edge_even (J : ℕ) : EvenLine (edge J) := by
  intro p hp
  rw [read_at _ (Nat.sub_le J p),read_at _ hp]
  simp only [edge]
  split_ifs <;> first | rfl | omega

theorem edge_sq (hJ : 2 ≤ J) : edge J ⬝ᵥ edge J = 2 := by
  conv_rhs => rw [show (2:ℝ) = 1+1 by norm_num]
  calc
    _ = edge J ⬝ᵥ ((Pi.single 0 1 + Pi.single (Fin.last J) 1) : Line J) := by
      rw [← edge_eq hJ]
    _ = _ := by rw [dotProduct_add,dotProduct_single_one,dotProduct_single_one]; simp [edge]

theorem edge_component (hJ : 2 ≤ J) (i : Index J) :
    ((J:ℝ)+1) * project J (edge J) i ^ 2 =
      8*cos (angle J i.val)^2 - if i = 0 then 4 else 0 := by
  rw [project,dot_edge hJ,mul_pow,mul_pow,scale,sq_sqrt
    (by have := Modes.multiplicity_pos i.val; positivity)]
  by_cases h : i = 0
  · subst i
    simp [angle,Modes.multiplicity]
    field_simp
    ring
  have e : i.val ≠ 0 := fun a => h (Fin.ext a)
  rw [Modes.multiplicity,ite_eq_right e,ite_eq_right h]
  field_simp
  ring

theorem cosine_sum (hJ : 2 ≤ J) :
    4 * (∑ i : Index J, cos (angle J i.val)^2) = (J:ℝ)+3 := by
  have a := congrArg (((J:ℝ)+1) * ·) (parseval hJ (edge_even J))
  rw [edge_sq hJ,mul_sum] at a
  simp only [edge_component hJ,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true] at a
  linarith

end
end Theory.PlaneWave.FullTrace
