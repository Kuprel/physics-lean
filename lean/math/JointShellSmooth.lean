import math.JointShellLines

/-!
# Regularity of polynomially weighted joint transforms
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

theorem time_step (a : Power D k w) (q : 0 < t+s) :
    HasDerivAt (fun r => lap D w (t+r)) (lap D (fun z => w z * -D.E z) (t+s)) s := by
  have h := (a.derivative q).comp s ((hasDerivAt_id' s).const_add t)
  rw [mul_one] at h
  exact h

theorem time_twice (a : Power D k w) (q : 0 < t) :
    Twice (fun s => lap D w (t+s)) := by
  apply twice_of_first (u:=fun s => lap D (fun z => w z * -D.E z) (t+s))
  · filter_upwards [lt_mem_nhds (neg_lt_zero.mpr q)] with s h using time_step a (by linarith)
  exact (time_step a.time (by simpa using q)).differentiableAt

theorem space_twice (a : Power D k w) (q : 0 < t) (x : Vec) (i : Fin 3) :
    Twice (fun s : ℝ => response D w t (x+s • axis i)) := by
  have l : (fun s : ℝ => response D w t (x+s • axis i)) = wave D w cos t x i := by
    funext s
    simp only [response,lap,phase,wave,inner_add_right,real_inner_smul_right,coord]
  rw [l]
  apply twice_of_first (u:=wave D (fun z => w z * D.P z i) (fun y => -sin y) t x i)
  · exact Eventually.of_forall fun s =>
      wave_deriv a q x i s continuous_cos continuous_sin.neg abs_cos_le_one
        (fun y => by rw [abs_neg]; exact abs_sin_le_one _) hasDerivAt_cos
  exact (wave_deriv (a.space i) q x i 0 (f:=fun y => -sin y) (g:=fun y => -cos y)
    continuous_sin.neg continuous_cos.neg (fun y => by rw [abs_neg]; exact abs_sin_le_one _)
    (fun y => by rw [abs_neg]; exact abs_cos_le_one _) (fun y => (hasDerivAt_sin y).neg)).differentiableAt

theorem Power.regular (a : Power D k w) : Regular (response D w) :=
  fun _ q x => ⟨time_twice (a.phase x) q,space_twice a q x⟩

theorem Power.multiply_mass (a : Power D k w) (n : ℕ) :
    Power D (k+n) (fun z => w z * D.mass z ^ n) := by
  have m := power_mass D n
  refine ⟨a.meas.mul m.meas,?_⟩
  filter_upwards [a.bound,m.bound] with z h j
  rw [abs_mul,pow_add]
  exact mul_le_mul h j (abs_nonneg _) ((abs_nonneg _).trans h)

theorem unit (D : Data X) : Power D 0 (fun _ => 1) :=
  ⟨measurable_const,ae_of_all _ fun _ => by simp⟩

end
end Theory.JointShell
