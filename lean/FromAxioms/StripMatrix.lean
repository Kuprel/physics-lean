import FromAxioms.StripSeparation
import FromAxioms.Stone

/-!
# Continuity of weak strip averages

A uniform operator norm bound makes both integrations continuous
in the input and test vector.
-/
namespace FromAxioms.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : ℝ → H ≃ₗᵢ[ℂ] H}

def matrix (J : ℝ → H ≃ₗᵢ[ℂ] H) (x y : H) (t : ℝ) := ⟪y,J t x⟫_ℂ

theorem matrix_bound (c : ∀ x, Continuous (fun t => J t x)) (x y : H) :
    Bounded (matrix J x y) :=
  ⟨continuous_const.inner (c x),‖y‖*‖x‖,fun t => (norm_inner_le_norm _ _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])⟩

private theorem integral_parameter {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (θ : ℝ) (g : X → ℝ → ℂ) (b : X → ℝ) (cb : Continuous b)
    (ct : ∀ x, Continuous (g x)) (cx : ∀ t, Continuous (fun x => g x t))
    (h : ∀ x t, ‖g x t‖ ≤ b x) : Continuous (fun x => sample θ (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound:=fun t => ‖w t‖ * (b x + 1))
  · exact .of_forall fun z => ((kernel_cont θ).mul (ct z)).aestronglyMeasurable
  · filter_upwards [cb.continuousAt.eventually (gt_mem_nhds (lt_add_one (b x)))] with z hz
    exact ae_of_all _ fun t => by
      rw [norm_mul,kernel_norm]
      exact mul_le_mul_of_nonneg_left ((h z t).trans hz.le) (norm_nonneg _)
  · exact w_int.norm.mul_const _
  exact ae_of_all _ fun t => (continuous_const.mul (cx t)).continuousAt

theorem matrix_cont (c : ∀ x, Continuous (fun t => J t x)) (θ φ : ℝ) :
    Continuous (fun z : H × H => sample θ (mean φ (matrix J z.1 z.2))) := by
  let b := fun z : H × H => ‖z.2‖ * ‖z.1‖
  have cb : Continuous b := continuous_snd.norm.mul continuous_fst.norm
  have e (z : H × H) (t : ℝ) : ‖matrix J z.1 z.2 t‖ ≤ b z :=
    (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  refine integral_parameter θ (fun z : H × H => mean φ (matrix J z.1 z.2))
    (fun z => (∫ t, ‖w t‖) * b z) (continuous_const.mul cb)
    (fun z => ((matrix_bound c z.1 z.2).mean φ).cont) (fun s => ?_) (fun z s => ?_)
  · refine integral_parameter φ (fun z : H × H => fun t => matrix J z.1 z.2 (s+t))
      b cb (fun z => ((matrix_bound c z.1 z.2).shift s).cont)
      (fun t => continuous_snd.inner ((J (s+t)).continuous.comp continuous_fst))
      (fun z t => e z (s+t))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (w_int.norm.mul_const (b z)) (ae_of_all _ fun t => ?_)
  rw [norm_mul,kernel_norm]
  exact mul_le_mul_of_nonneg_left (e z _) (norm_nonneg _)

end
end FromAxioms.StripIntegral
