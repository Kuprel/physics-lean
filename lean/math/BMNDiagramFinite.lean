import math.BMNDiagramConvergence
import math.BMNDiagramRatio

/-!
# Common finite limit of the two regulated master integrals
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

/-- The five line indices are (1,1,1,1+r e,1+e), the dimension is
4-2e, and the external momentum squared is one. -/
def integral (r e : ℝ) :=
  Gamma (1+(3+r)*e)/(Gamma (1+r*e)*Gamma (1+e))*period r e

def master (r e : ℝ) := integral r e/(e*line 1 1 e)^2

theorem master_normalization {e : ℝ} (p : 0 < e) (r : ℝ) :
    e^2*master r e = integral r e/line 1 1 e^2 := by
  rw [master,mul_pow,← div_div,mul_div_assoc',mul_div_cancel₀ _ (pow_ne_zero _ p.ne')]

theorem gamma_limit {f : ℝ → ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => Gamma (1+f e)) (𝓝[>] 0) (𝓝 1) := by
  have p : ContinuousAt Gamma 1 :=
    (differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
  have a := h.const_add 1
  rw [add_zero] at a
  simpa only [Gamma_one] using! p.tendsto.comp a

theorem integral_limit {ρ : ℝ → ℝ} (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), ρ e ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e => integral (ρ e) e) (𝓝[>] 0) (𝓝 (period 0 0)) := by
  have a := (regulator.const_mul 3).add (vanishing hr)
  rw [mul_zero,add_zero] at a
  have b := (gamma_limit a).div ((gamma_limit (vanishing hr)).mul
    (gamma_limit regulator)) (by norm_num)
  simpa only [integral,add_mul,one_mul,div_one,Pi.div_apply] using (b.mul (period_limit hr))

theorem master_limit {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Tendsto (master r) (𝓝[>] 0) (𝓝 (period 0 0)) := by
  have k := integral_limit (ρ := fun _ => r) (Eventually.of_forall fun _ => hr)
  simpa only [one_pow,div_one] using! k.div (pole.pow 2) (by norm_num)

theorem both_limits :
    Tendsto (master 0) (𝓝[>] 0) (𝓝 (period 0 0)) ∧
    Tendsto (master 1) (𝓝[>] 0) (𝓝 (period 0 0)) :=
  ⟨master_limit (left_mem_Icc.mpr zero_le_one),master_limit (right_mem_Icc.mpr zero_le_one)⟩

end
end Theory.PlaneWave.Diagram
