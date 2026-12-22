import math.StripSeparation

/-!
# Two successive strip averages

The four corner terms are the three matrix coefficients of a double
resolvent, with the middle coefficient occurring twice.
-/
namespace Theory.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

def scale (θ : ℝ) := Real.exp (θ/2)

theorem scale_pos (θ : ℝ) : 0 < scale θ := Real.exp_pos _

def edges (k : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (k:ℂ)*F (1/2 + z) + (k:ℂ)⁻¹*F (-(1/2) + z)

structure Band (F : ℂ → ℂ) (r : ℝ) : Prop where
  diff : Differentiable ℂ F
  bound : ∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ r → ‖F z‖ ≤ C

variable {F : ℂ → ℂ} {r : ℝ}

theorem Band.shift (d : Band F r) (s : ℝ) : Band (fun z => F (z + axis s)) r := by
  obtain ⟨C,hC⟩ := d.bound
  exact ⟨d.diff.comp (differentiable_id.add (differentiable_const _)),C,
    fun z h => hC _ (by simpa [axis] using h)⟩

theorem Band.edges (d : Band F 1) (k : ℝ) : Band (edges k F) (1/2) := by
  obtain ⟨C,hC⟩ := d.bound
  refine ⟨?_,‖(k:ℂ)‖ * C + ‖(k:ℂ)⁻¹‖ * C,fun z hz => ?_⟩
  · unfold StripIntegral.edges
    have e := d.diff
    fun_prop
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    rw [abs_le] at hz ⊢
    norm_num
    constructor <;> linarith [hz.1,hz.2]
  refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
  rw [abs_le] at hz ⊢
  norm_num
  constructor <;> linarith [hz.1,hz.2]

theorem corners (F : ℂ → ℂ) (k l : ℝ) (z : ℂ) :
    edges k (edges l F) z =
      (k:ℂ)*((l:ℂ)*F (1+z)+(l:ℂ)⁻¹*F z) +
      (k:ℂ)⁻¹*((l:ℂ)*F z+(l:ℂ)⁻¹*F (-1+z)) := by
  unfold edges
  rw [show (1/2 : ℂ)+(1/2+z) = 1+z by ring,
    show (-(1/2) : ℂ)+(1/2+z) = z by ring,
    show (1/2 : ℂ)+(-(1/2)+z) = z by ring,
    show (-(1/2) : ℂ)+(-(1/2)+z) = -1+z by ring]

end
end Theory.StripIntegral
