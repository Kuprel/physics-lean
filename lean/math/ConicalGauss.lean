import math.ConicalMetric

/-!
# Four-dimensional electric charge from a flux integral

The scalar coupling Φ³ multiplies the electric strength. The sign
of the oriented integral is fixed by choosing the circle momentum
as positive for e > 0. The factor 1/(16πG) is the Maxwell kinetic
normalization of the Einstein-frame action.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Matrix

def inverseTensor (L m e r θ : ℝ) :=
  inverse r⁻¹ (lapse L m e r) (4*(1/L^2)) (sin θ)⁻¹

def electric (e r : ℝ) := field (-(2*e*(r⁻¹)^3)) 0

def flux (L m e r θ : ℝ) :=
  let gi := inverseTensor L m e r θ
  (-Real.sqrt (-(tensor L m e r θ).det)) * r^3 * (gi * electric e r * gi) 1 0

def charge (L G m e r : ℝ) :=
  (∫ θ in (0:ℝ)..π, ∫ _ in (0:ℝ)..(2*π), flux L m e r θ) / (16*π*G)

variable {L G m e r θ : ℝ}

theorem determinant (L m e r θ : ℝ) :
    (tensor L m e r θ).det = -(r^2*sectionScale L*sin θ)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp [tensor,metric,Fin.sum_univ_four,det_fin_three,Matrix.submatrix_apply,
    Fin.succAbove,Fin.succ,Fin.castSucc]
  ring

theorem nonsingular (hL : 0 < L) (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (m e : ℝ) :
    (tensor L m e r θ).det < 0 ∧ tensor L m e r θ * inverseTensor L m e r θ = 1 := by
  have := positive_scale hL
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [determinant]
  exact ⟨neg_neg_of_pos (by positivity),invertible _ (mul_inv_cancel₀ hr.ne')
    (by unfold sectionScale; field_simp) (mul_inv_cancel₀ hs.ne')⟩

theorem fields (e : ℝ) (x : Fin 4 → ℝ) :
    (field (strength e) 0).map (fun y : Fn => y.val x) = electric e (R.val x) := by
  have k : (2:Fn) = Schwarzschild.constFn 2 := (map_ofNat _ 2).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [field,electric,strength,k,Schwarzschild.constFn,R,U,AntiDeSitter.expCoord,exp_neg]

theorem density (hL : 0 < L) (hr : 0 < r) (hθ : θ ∈ Set.Icc 0 π) (m e : ℝ) :
    flux L m e r θ = 2*e*sectionScale L*sin θ := by
  have := positive_scale hL
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  dsimp only [flux,inverseTensor,electric]
  rw [determinant,neg_neg,Real.sqrt_sq (by positivity),raised]
  simp [field]
  field_simp

theorem gauss (hL : 0 < L) (hr : 0 < r) (G m e : ℝ) :
    charge L G m e r = sectionScale L*e/(2*G) := by
  have h : Set.EqOn (fun θ => ∫ _ in (0:ℝ)..(2*π), flux L m e r θ)
      (fun θ => (2*π)*(2*e*sectionScale L*sin θ)) (Set.uIcc 0 π) := by
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    simp [density hL hr hθ]
    ring
  rw [charge,intervalIntegral.integral_congr h,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_sin,cos_zero,cos_pi]
  have hn : π ≠ 0 := pi_ne_zero
  field_simp
  ring

end
end Theory.ThermalSphere
