import math.MassAverage

/-!
# Even moments on bounded mass intervals

Square the mass and divide by the square of the energy cutoff. The
result lies in the unit interval, where polynomial approximation
determines the law. The nonnegative square root recovers the mass.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

open MassUV

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R : ℝ}

def normalized (R x : ℝ) := (x/R)^2

theorem compact_positive (p : 0 < R) (b : ∀ᵐ x ∂μ, x ∈ Icc 0 R) :
    Positive (sample μ (fun _ => 1) (normalized R)) := by
  refine positive_sample (integrable_const _) (ae_of_all _ fun _ => zero_le_one)
    (by unfold normalized; fun_prop) ?_
  filter_upwards [b] with x h
  exact ⟨sq_nonneg _,pow_le_one₀ (div_nonneg h.1 p.le) ((div_le_one p).mpr h.2)⟩

omit [IsFiniteMeasure μ] in
theorem compact_power (μ : Measure ℝ) (R : ℝ) (n : ℕ) :
    sample μ (fun _ => 1) (normalized R) (fun x => x^n) =
    (∫ x, x^(2*n) ∂μ)/R^(2*n) := by
  simp only [sample,normalized,one_mul,← pow_mul,div_pow,integral_div]

omit [IsFiniteMeasure μ] in
theorem recover (p : 0 < R) (b : ∀ᵐ x ∂μ, x ∈ Icc 0 R) (f : ℝ → ℝ) :
    sample μ (fun _ => 1) (normalized R) (fun u => f (√u * R)) = ∫ x, f x ∂μ := by
  apply integral_congr_ae
  filter_upwards [b] with x h
  rw [one_mul,normalized,sqrt_sq (div_nonneg h.1 p.le),div_mul_cancel₀ _ p.ne']

theorem compact_unique (p : 0 < R) (a : ∀ᵐ x ∂μ, x ∈ Icc 0 R)
    (b : ∀ᵐ x ∂ν, x ∈ Icc 0 R)
    (h : ∀ n : ℕ, (∫ x, x^(2*n) ∂μ) = ∫ x, x^(2*n) ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [← recover p a,← recover p b]
  apply tendsto_nhds_unique (tendsto_const_nhds (f:=atTop (α:=ℕ)))
  refine transfer (A:= fun _ => sample μ (fun _ => 1) (normalized R))
    (Eventually.of_forall fun _ => compact_positive p a)
    (compact_positive p b) (fun n => ?_) (by fun_prop)
  simp only [compact_power,h]
  exact tendsto_const_nhds

end
end Theory.JointShell
