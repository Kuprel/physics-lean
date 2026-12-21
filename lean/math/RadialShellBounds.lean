import math.AbelPositive

/-!
# Radial energy shells in successive even dimensions

Each dimension step multiplies the threshold factor by the square
of spatial momentum. Polynomial growth is absorbed by an arbitrarily
small amount of positive time.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

def momentum (m E : ℝ) := √(E^2-m^2)
def weight (n : ℕ) (t m E : ℝ) := momentum m E ^ (2*n+1)*exp (-t*E)
def kernel (n : ℕ) (t m : ℝ) := ∫ E in Ioi m, weight n t m E
def total (μ : Measure ℝ) (n : ℕ) (t : ℝ) := ∫ m, kernel n t m ∂μ

theorem momentum_pos (h : 0 ≤ m) (b : m < E) : 0 < momentum m E :=
  sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ b h (by decide)))

theorem momentum_le (h : 0 ≤ E) (m : ℝ) : momentum m E ≤ E :=
  sqrt_le_iff.mpr ⟨h,sub_le_self _ (sq_nonneg m)⟩

theorem square (h : 0 ≤ m) (b : m ≤ E) : momentum m E ^ 2 = E^2-m^2 :=
  sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ h b 2))

theorem zero_weight (t m : ℝ) : weight 0 t m = MassProfile.shell t m := by
  funext E
  simp [weight,momentum,MassProfile.shell]

theorem zero_kernel (t : ℝ) : kernel 0 t = MassProfile.kernel t := by
  ext m
  rw [kernel,zero_weight,MassProfile.kernel]

theorem weight_nonneg (n : ℕ) (t m E : ℝ) : 0 ≤ weight n t m E := by
  unfold weight momentum
  positivity

theorem kernel_nonneg (n : ℕ) (t m : ℝ) : 0 ≤ kernel n t m :=
  integral_nonneg (weight_nonneg n t m)

theorem weight_anti (n : ℕ) (m : ℝ) (b : s ≤ t) (q : 0 ≤ E) :
    weight n t m E ≤ weight n s m E := by
  unfold weight momentum
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg b) q)) (by positivity)

theorem damp (n : ℕ) (p : s < t) (q : 0 ≤ E) :
    E^n * exp (-t*E) ≤ (n.factorial:ℝ)/(t-s)^n*exp (-s*E) := by
  have v := sub_pos.mpr p
  have a := Real.pow_div_factorial_le_exp _ (mul_nonneg v.le q) n
  rw [mul_pow,div_le_iff₀ (by positivity)] at a
  have b := mul_le_mul_of_nonneg_right a (exp_pos (-t*E)).le
  rw [mul_right_comm (exp _),← exp_add,show (t-s)*E + -t*E = -s*E by ring] at b
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ ((t-s)^n),← mul_assoc]
  exact b.trans_eq (mul_comm _ _)

theorem majorant (k n : ℕ) (p : s < t) (q : 0 ≤ E) (m : ℝ) :
    E^k * weight n t m E ≤ ((k+2*n).factorial:ℝ) / (t-s)^(k+2*n) * MassProfile.shell s m E := by
  have y : 0 ≤ momentum m E := sqrt_nonneg _
  rw [weight,pow_succ,show MassProfile.shell s m E = momentum m E * exp (-s*E) by rfl]
  calc
    _ ≤ E^k*(E^(2*n)*momentum m E * exp (-t*E)) := by gcongr; exact momentum_le q m
    _ = E^(k+2*n)*exp (-t*E)*momentum m E := by rw [pow_add]; ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (damp _ p q) y).trans_eq ?_
      ring

end
end Theory.RadialShell
