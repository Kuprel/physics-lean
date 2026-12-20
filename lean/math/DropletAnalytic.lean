import math.DropletPencil
import math.UpperExtension
import math.VectorIntegral

/-!
# Analyticity of bounded droplet fields along interior lines

The complex extension is local. Its majorant is a constant multiple
of the original integrable kernel. No integrability of the boundary
field over the entire plane is assumed.
-/
namespace Theory.Droplet.Pencil
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {C y : ℝ}

def along (f : ℂ → E) (x : ℂ) (y : ℝ) (v : ℂ) (h : ℝ) (w : ℂ) :=
  (↑(π⁻¹ : ℝ) : ℂ) • ∫ z, rational x y v h z w • f z

omit [CompleteSpace E] in
theorem along_real (f : ℂ → E) (x : ℂ) (y : ℝ) (v : ℂ) (h t : ℝ) :
    along f x y v h t = extend f (x + t • v) (y+t*h) := by
  simp only [along, real_axis, Complex.coe_smul, extend]

theorem along_analytic (hc : Continuous f) (hb : ∀ z, ‖f z‖ ≤ C)
    (x : ℂ) (hy : 0 < y) (v : ℂ) (h : ℝ) : AnalyticAt ℂ (along f x y v h) 0 := by
  have d : DifferentiableOn ℂ (fun w => ∫ z, rational x y v h z w • f z) (window y v h) := by
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    refine VectorIntegral.analytic_integral (F := fun w z => rational x y v h z w • f z)
      ((window_open y v h).mem_nhds hu) ?_ ?_
      (((kernel_integrable x hy).const_mul (4 * (y + |h|)^2 / y^2)).mul_const C) ?_
    · intro w hw
      refine Continuous.aestronglyMeasurable (Continuous.smul ?_ hc)
      have a : Continuous (fun z => den x y v h z w) := by
        unfold den linear sqDist
        fun_prop
      exact continuous_const.div (a.pow 2) (fun z => pow_ne_zero _ (nonzero hy hw x z))
    · intro z w hw
      refine DifferentiableAt.smul_const ?_ _
      unfold rational
      apply DifferentiableAt.div
      · fun_prop
      · unfold den
        fun_prop
      · exact pow_ne_zero _ (nonzero hy hw x z)
    · intro z w hw
      rw [norm_smul]
      exact mul_le_mul (bound hy hw x z) (hb z) (norm_nonneg _)
        (mul_nonneg (by positivity) (kernel_nonneg _ _ _))
  exact (d.analyticOnNhd (window_open _ _ _) 0 (center hy _ _)).const_smul (c := (↑(π⁻¹ : ℝ) : ℂ))

theorem line_analytic (hc : Continuous f) (hb : ∀ z, ‖f z‖ ≤ C)
    (x : ℂ) (y : ℝ) (v : ℂ) (h t : ℝ) (ht : 0 < y + t*h) :
    AnalyticAt ℝ (fun r => extend f (x + r • v) (y + r*h)) t := by
  let g (r : ℝ) := Complex.ofReal (r-t)
  have hg : AnalyticAt ℝ g t :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have k : AnalyticAt ℝ (along f (x + t • v) (y+t*h) v h) 0 :=
    (along_analytic hc hb (x + t • v) ht v h).restrictScalars
  have e : along f (x + t • v) (y+t*h) v h ∘ g =
      fun r => extend f (x + r • v) (y + r*h) := by
    funext r
    rw [Function.comp_apply, show g r = ↑(r-t) from rfl, along_real,
      add_assoc, ← add_smul, add_sub_cancel, show y + t*h + (r-t)*h = y + r*h by ring]
  rw [← e]
  exact k.comp_of_eq hg (by simp [g])

end
end Theory.Droplet.Pencil
