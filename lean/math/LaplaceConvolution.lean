import math.LaplaceUniqueness

/-!
# Addition and convolution of positive Laplace measures

Finite exponential readings imply local finiteness for both laws.
This allows product integration even for infinite total mass.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

theorem Represents.add (r : Represents F μ) (s : Represents G ν) :
    Represents (fun t => F t + G t) (μ+ν) := by
  refine ⟨ae_add_measure_iff.mpr ⟨r.support,s.support⟩,fun t p =>
    (r.finite t p).add_measure (s.finite t p),fun t p => ?_⟩
  rw [integral_add_measure (r.finite t p) (s.finite t p),← r.value t p,← s.value t p]

theorem Represents.convolution (r : Represents F μ) (s : Represents G ν) :
    Represents (fun t => F t * G t) (μ ∗ ν) := by
  let := r.locally_finite
  let := s.locally_finite
  have h : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  have e (t : ℝ) : (fun y => exp (-t*y)) ∘ (fun z : ℝ × ℝ => z.1+z.2) =
      (fun z => exp (-t*z.1)*exp (-t*z.2)) := by
    ext z
    rw [Function.comp_apply,mul_add,exp_add]
  refine ⟨?_,fun t p => ?_,fun t p => ?_⟩
  · rw [Measure.conv,ae_map_iff h.aemeasurable measurableSet_Ici]
    refine (Measure.ae_prod_iff_ae_ae (p:=fun z : ℝ × ℝ => 0 ≤ z.1+z.2)
      (measurableSet_le measurable_const h)).mpr ?_
    exact r.support.mono fun _ u => s.support.mono fun _ v => add_nonneg u v
  · rw [Measure.conv,integrable_map_measure (by fun_prop) h.aemeasurable,e]
    exact (r.finite t p).mul_prod (s.finite t p)
  rw [Measure.conv,integral_map h.aemeasurable (by fun_prop)]
  simp only [mul_add,exp_add]
  rw [r.value t p,s.value t p]
  exact (integral_prod_mul (fun x => exp (-t*x)) (fun x => exp (-t*x))).symm

end
end Theory.LaplaceTests
