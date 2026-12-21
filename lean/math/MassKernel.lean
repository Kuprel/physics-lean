import math.MassProfile

/-!
# Exact evaluation of the threshold factor

The change of variables uses an injective map on the whole positive
axis. No large-time approximation is used.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter

def shell (t x E : ℝ) := √(E^2-x^2)*exp (-t*E)
def kernel (t x : ℝ) := ∫ E in Ioi x, shell t x E

variable {x t : ℝ}

theorem change (p : 0 < t) (g : ℝ → ℝ) (x : ℝ) :
    (∫ E in Ioi x, g E) = ∫ u in Ioi (0:ℝ), t⁻¹*g (x + t⁻¹*u) := by
  let f := fun u => x + t⁻¹*u
  have a : f '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨u,h,rfl⟩
      exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr p) h)
    intro h
    exact ⟨t*(y-x),mul_pos p (sub_pos.mpr h),by simp [f,inv_mul_cancel_left₀ p.ne']⟩
  have b : Function.Injective f := by
    intro u v e
    exact mul_left_cancel₀ (inv_ne_zero p.ne') (add_left_cancel e)
  have c (u : ℝ) : HasDerivAt f t⁻¹ u := by
    simpa only [mul_one] using! (((hasDerivAt_id' u).const_mul t⁻¹).const_add x)
  rw [← a,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (c u).hasDerivWithinAt) b.injOn]
  simp only [abs_of_pos (inv_pos.mpr p),smul_eq_mul,f]

theorem scaled_shell (h : 0 ≤ x) (p : 0 < t) (u : ℝ) :
    t⁻¹ * shell t x (x + t⁻¹*u) =
      (exp (-t*x)/(t*√t)) * density x t⁻¹ u := by
  have a : (x+t⁻¹*u)^2-x^2 = u*(t⁻¹*u+2*x)/t := by ring
  have b : -t*(x+t⁻¹*u) = -t*x + -u := by field_simp; ring
  rw [shell,a,Real.sqrt_div' _ p.le,b,Real.exp_add,density,abs_of_nonneg h]
  ring

theorem kernel_eq (h : 0 ≤ x) (p : 0 < t) :
    kernel t x = exp (-t*x)/(t*√t)*profile x t⁻¹ := by
  rw [kernel,change p,profile,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => scaled_shell h p u

theorem kernel_pos (h : 0 ≤ x) (b : 1 ≤ t) : 0 < kernel t x := by
  have p := zero_lt_one.trans_le b
  rw [kernel_eq h p]
  exact mul_pos (by positivity) (pos (inv_pos.mpr p).le (inv_le_one_of_one_le₀ b)
    (.inl (inv_pos.mpr p)))

theorem shell_integrable (h : 0 ≤ x) (b : 1 ≤ t) :
    IntegrableOn (shell t x) (Ioi x) := by
  by_contra e
  exact (kernel_pos h b).ne' (integral_undef e)

end
end Theory.MassProfile
