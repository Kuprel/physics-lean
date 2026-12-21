import math.WilsonSpectrum

/-!
# Simple functions of the joint spectral variable

The scalar product of two such vectors, with an intervening spectral
projection, is the integral of the two functions on that region.
-/
namespace Theory.PointSpectrum
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory WilsonSpectrum
open scoped InnerProductSpace Classical

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : Resolution X H} {s t : Set X} {μ : Measure X}

structure Valid (P : Resolution X H) : Prop where
  finite : ∀ v, IsFiniteMeasure (P.diag v)
  full : P.proj univ = ContinuousLinearMap.id ℂ H

def action (P : Resolution X H) (f : SimpleFunc X ℝ) :=
  ∑ a ∈ f.range, (a:ℂ) • P.proj (f ⁻¹' {a})

theorem split (g : SimpleFunc X ℝ) {f : X → ℝ} (j : Integrable f μ) (s : Set X) :
    (∫ x in s, f x*g x ∂μ) = ∑ a ∈ g.range, a*(∫ x in s ∩ (g ⁻¹' {a}), f x ∂μ) := by
  have e (a : ℝ) : a*(∫ x in s ∩ (g ⁻¹' {a}), f x ∂μ) =
      ∫ x in s, a*(g ⁻¹' {a}).indicator f x ∂μ := by
    rw [integral_const_mul,integral_indicator (g.measurableSet_preimage _),
      Measure.restrict_restrict (g.measurableSet_preimage _),inter_comm]
  simp_rw [e]
  rw [← integral_finsetSum _ (fun a _ =>
    (j.integrableOn.indicator (g.measurableSet_preimage {a})).const_mul a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single_of_mem (g x) (g.mem_range_self x),
    indicator_of_mem (show x ∈ g ⁻¹' {g x} from rfl),mul_comm]
  intro y _ h
  rw [indicator_of_notMem (show x ∉ g ⁻¹' {y} from Ne.symm h),mul_zero]

theorem one_side (d : Valid P) (b : MeasurableSet s) (v : H) (g : SimpleFunc X ℝ) :
    ⟪v,P.proj s (action P g v)⟫_ℂ = ↑(∫ x in s, g x ∂P.diag v) := by
  let := d.finite v
  have u := split g (integrable_const (μ:=P.diag v) (1:ℝ)) s
  simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one] at u
  rw [u,Complex.ofReal_sum,action,sum_apply,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_apply,map_smul,inner_smul_right,
    ← ContinuousLinearMap.comp_apply,P.mul b (g.measurableSet_preimage _),
    Complex.ofReal_mul,P.eval (b.inter (g.measurableSet_preimage _))]

theorem pairing (d : Valid P) (b : MeasurableSet s) (v : H) (f g : SimpleFunc X ℝ) :
    ⟪action P f v,P.proj s (action P g v)⟫_ℂ =
      ↑(∫ x in s, g x * f x ∂P.diag v) := by
  let := d.finite v
  rw [split f g.integrable_of_isFiniteMeasure,Complex.ofReal_sum,action,
    sum_apply,sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  have c := f.measurableSet_preimage {a}
  rw [smul_apply,inner_smul_left,Complex.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_right,P.adj c,
    ← ContinuousLinearMap.comp_apply,P.mul c b,inter_comm,
    one_side d (b.inter c),Complex.ofReal_mul]

end
end Theory.PointSpectrum
