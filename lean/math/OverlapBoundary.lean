import math.OverlapRange

/-!
# Two observations can be moved to the boundary

The missing reading can always be chosen to make the Gram
determinant zero. This also holds when the missing entry is the
affinity.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

def boundary (f u v : ℝ) := (v-u*f)^2 = (f-u^2)*(1-f^2)

def det (f u v : ℝ) := (f-u^2)*(1-f^2) - (v-u*f)^2

theorem Allowed.swap (h : Allowed f u v) : Allowed f v u := by
  have i : (u-v*f)^2 ≤ (f-v^2)*(1-f^2) := by linarith only [h.gram]
  have k : v^2 ≤ f := by
    rcases h.f_le.eq_or_lt with rfl|p
    · have n := h.gram
      norm_num at n
      have e : v = u := by nlinarith only [n,sq_nonneg (v-u)]
      rw [e]
      exact h.square
    have d := sub_pos.mpr (pow_lt_one₀ h.f_nn p (by decide : (2:ℕ) ≠ 0))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((sq_nonneg _).trans i) d)
  exact ⟨h.f_nn,h.f_le,h.v_nn,h.u_nn,k,by rw [mul_comm]; exact h.middle,i⟩

theorem fix_fu (h : Allowed f u v) :
    ∃ z, Allowed f u z ∧ boundary f u z := by
  let z := u*f + √((f-u^2)*(1-f^2))
  have p : 0 ≤ (f-u^2)*(1-f^2) :=
    mul_nonneg (sub_nonneg.mpr h.square) (sub_nonneg.mpr (pow_le_one₀ h.f_nn h.f_le))
  have r : v ≤ z := by
    have i := Real.sqrt_le_sqrt h.gram
    rw [Real.sqrt_sq_eq_abs] at i
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans i)
  have q : boundary f u z := by
    unfold z boundary
    rw [add_sub_cancel_left,Real.sq_sqrt p]
  exact ⟨z,⟨h.f_nn,h.f_le,h.u_nn,h.v_nn.trans r,h.square,h.middle.trans
    (mul_le_mul_of_nonneg_left r h.u_nn),le_of_eq q⟩,q⟩

theorem fix_uv (h : Allowed f u v) :
    ∃ z, Allowed z u v ∧ boundary z u v := by
  have c : Continuous (fun z => det z u v) := by unfold det; fun_prop
  have d : det (u^2) u v ≤ 0 := by rw [det,sub_self,zero_mul,zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)
  obtain ⟨z,k,e⟩ := intermediate_value_Icc h.square c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (det (u^2) u v) (det f u v) from ⟨d,sub_nonneg.mpr h.gram⟩)
  have n := (sq_nonneg u).trans k.1
  have b : boundary z u v := (sub_eq_zero.mp e).symm
  exact ⟨z,⟨n,k.2.trans h.f_le,h.u_nn,h.v_nn,k.1,
    (pow_le_pow_left₀ n k.2 2).trans h.middle,le_of_eq b⟩,b⟩

end
end Theory.OverlapDimension
