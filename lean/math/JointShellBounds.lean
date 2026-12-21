import math.RadialShellBounds

/-!
# Joint energy and momentum in the forward cone

Any product of components of momentum, energy and mass of degree n
is bounded by the nth power of energy. Positive time makes the
bound integrable for every finite joint distribution.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

abbrev Vec := EuclideanSpace ℝ (Fin 3)

structure Data (X : Type) [MeasurableSpace X] where
  E : X → ℝ
  P : X → Vec
  energy : Measurable E
  momentum : Measurable P
  law : Measure X
  finite : IsFiniteMeasure law
  cone : ∀ᵐ z ∂law, ‖P z‖ ≤ E z

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

def Data.mass (D : Data X) (z : X) := √(D.E z ^ 2 - ‖D.P z‖ ^ 2)

theorem Data.mass_meas (D : Data X) : Measurable D.mass :=
  ((D.energy.pow_const 2).sub (D.momentum.norm.pow_const 2)).sqrt

theorem Data.positive (D : Data X) : ∀ᵐ z ∂D.law, 0 ≤ D.E z :=
  D.cone.mono fun _ h => (norm_nonneg _).trans h

theorem Data.dispersion (D : Data X) :
    ∀ᵐ z ∂D.law, D.mass z ^ 2 = D.E z ^ 2 - ‖D.P z‖ ^ 2 := by
  filter_upwards [D.cone] with z h
  exact sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h _))

theorem Data.mass_le (D : Data X) :
    ∀ᵐ z ∂D.law, D.mass z ≤ D.E z := by
  filter_upwards [D.positive] with z h
  exact RadialShell.momentum_le h ‖D.P z‖

theorem Data.finite_at (D : Data X) (n : ℕ) (a : 0 < t) :
    Integrable (fun z => D.E z ^ n * exp (-t*D.E z)) D.law := by
  let := D.finite
  refine (integrable_const ((n.factorial:ℝ)/t^n)).mono'
    (by have := D.energy; fun_prop) ?_
  filter_upwards [D.positive] with z h
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [sub_zero,neg_zero,zero_mul,exp_zero,mul_one] using RadialShell.damp n a h

structure Power (D : Data X) (k : ℕ) (w : X → ℝ) : Prop where
  meas : Measurable w
  bound : ∀ᵐ z ∂D.law, |w z| ≤ D.E z ^ k

theorem power_mass (D : Data X) (k : ℕ) : Power D k (fun z => D.mass z ^ k) := by
  refine ⟨D.mass_meas.pow_const _,?_⟩
  filter_upwards [D.mass_le] with z h
  have b : 0 ≤ D.mass z := sqrt_nonneg _
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ b h _

theorem Power.mul (a : Power D k w) {g : X → ℝ} (b : Measurable g)
    (q : ∀ᵐ z ∂D.law, |g z| ≤ D.E z) : Power D (k+1) (fun z => w z * g z) := by
  refine ⟨a.meas.mul b,?_⟩
  filter_upwards [a.bound,q] with z c d
  rw [abs_mul,pow_succ]
  exact mul_le_mul c d (abs_nonneg _) ((abs_nonneg _).trans c)

theorem Power.bound_exp (a : Power D k w) (t : ℝ) :
    ∀ᵐ z ∂D.law, ‖w z * exp (-t * D.E z)‖ ≤ D.E z ^ k * exp (-t * D.E z) := by
  filter_upwards [a.bound] with z h
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem Power.finite (a : Power D k w) (b : 0 < t) :
    Integrable (fun z => w z * exp (-t*D.E z)) D.law :=
  (D.finite_at k b).mono' (by have c := a.meas; have j := D.energy; fun_prop) (a.bound_exp t)

end
end Theory.JointShell
