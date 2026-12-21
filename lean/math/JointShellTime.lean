import math.JointShellBounds

/-!
# Two time derivatives in the joint distribution

Keeping the spatial phase fixed, two derivatives insert energy squared.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

def lap (D : Data X) (w : X → ℝ) (t : ℝ) :=
  ∫ z, w z * exp (-t*D.E z) ∂D.law

def phase (D : Data X) (w : X → ℝ) (x : Vec) (z : X) :=
  w z * cos ⟪D.P z,x⟫_ℝ

def response (D : Data X) (w : X → ℝ) (t : ℝ) (x : Vec) :=
  lap D (phase D w x) t

theorem Power.test (a : Power D k w) {f : X → ℝ} (c : Measurable f)
    (u : ∀ z, |f z| ≤ 1) : Power D k (fun z => w z * f z) := by
  refine ⟨a.meas.mul c,?_⟩
  filter_upwards [a.bound] with z h
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (u z)).trans h

theorem Power.phase (a : Power D k w) (x : Vec) : Power D k (JointShell.phase D w x) :=
  a.test (by have := D.momentum; fun_prop) (fun _ => abs_cos_le_one _)

theorem Power.time (a : Power D k w) :
    Power D (k+1) (fun z => w z * -D.E z) := by
  apply a.mul D.energy.neg
  filter_upwards [D.positive] with z h
  rw [Pi.neg_apply,abs_neg,abs_of_nonneg h]

theorem Power.derivative (a : Power D k w) (q : 0 < t) :
    HasDerivAt (lap D w) (lap D (fun z => w z * -D.E z) t) t := by
  have e := D.energy
  have m := a.meas
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s z => w z * exp (-s*D.E z))
    (F':=fun s z => w z * -D.E z * exp (-s*D.E z))
    (lt_mem_nhds (half_lt_self q))
    (Eventually.of_forall fun _ => by fun_prop) (a.finite q) (by fun_prop)
    (by
      filter_upwards [D.positive,a.time.bound] with z h b
      intro s p
      have v : t/2 < s := p
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul b (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg v.le) h))
        (exp_pos _).le (by positivity))
    (D.finite_at (k+1) (half_pos q))
    (by
      filter_upwards with z
      intro s _
      refine (((hasDerivAt_id' s).neg.mul_const (D.E z)).exp.const_mul (w z)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring)
  exact d.2

theorem time_second (a : Power D k w) (q : 0 < t) (x : Vec) :
    deriv (deriv fun s => response D w (t+s) x) 0 =
    response D (fun z => w z * D.E z ^ 2) t x := by
  have step {g : X → ℝ} {j : ℕ} (u : Power D j g) {s : ℝ} (p : 0 < t+s) :
      deriv (fun r => lap D g (t+r)) s = lap D (fun z => g z * -D.E z) (t+s) := by
    have h := (u.derivative p).comp s ((hasDerivAt_id' s).const_add t)
    rw [mul_one] at h
    exact h.deriv
  have e : deriv (fun s => response D w (t+s) x) =ᶠ[𝓝 (0:ℝ)]
      fun s => lap D (fun z => phase D w x z * -D.E z) (t+s) := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr q)] with s h
    exact step (a.phase x) (by linarith)
  rw [e.deriv_eq,step (a.phase x).time (by simpa using q),add_zero]
  apply integral_congr_ae
  filter_upwards with z
  dsimp [phase]
  ring

end
end Theory.JointShell
