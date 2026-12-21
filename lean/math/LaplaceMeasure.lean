import math.LaplaceCutoff

/-!
# A Laplace representation with no time-zero bound

A function passing all finite tests against positive exponential
combinations has a nonnegative spectral measure on the half-line,
integrable after damping by every positive time.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped CompactlySupported Real
open CompactlySupportedContinuousMap

variable {F : ℝ → ℝ}

structure Represents (F : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  support : ∀ᵐ E ∂μ, 0 ≤ E
  finite : ∀ t : ℝ, 0 < t → Integrable (fun E => Real.exp (-t * E)) μ
  value : ∀ t : ℝ, 0 < t → F t = ∫ E, Real.exp (-t * E) ∂μ

theorem comparison (p : Positive F) :
    ∃ μ : Measure ℝ, IsFiniteMeasureOnCompacts μ ∧
      ∀ (b : Combo) (g : C_c(ℝ,ℝ)), (∀ E, 0 ≤ atEnergy E b + g E) →
        0 ≤ eval F b + ∫ E, g E ∂μ := by
  obtain ⟨L,k,h⟩ := extension p
  let f : C_c(ℝ,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (L.comp (LinearMap.inr ℝ Combo C_c(ℝ,ℝ))) (fun g u => by
      apply h (0,g)
      intro E
      change 0 ≤ atEnergy E 0 + g E
      rw [map_zero,zero_add]
      exact u E)
  refine ⟨RealRMK.rieszMeasure f,by infer_instance,fun b g e => ?_⟩
  rw [RealRMK.integral_rieszMeasure,← k]
  change 0 ≤ L (b,0) + L (0,g)
  rw [← map_add,show (b,(0:C_c(ℝ,ℝ))) + (0,g) = (b,g) by simp]
  exact h _ e

theorem recover (p : Positive F) :
    ∃ μ : Measure ℝ, IsFiniteMeasureOnCompacts μ ∧
      ∀ t : Time, Integrable (cost t) μ ∧ F t = ∫ E, cost t E ∂μ := by
  obtain ⟨μ,i,h⟩ := comparison p
  refine ⟨μ,i,fun t => ?_⟩
  have u (n : ℕ) : (∫ E, compact t n E ∂μ) ≤ F t := by
    have k := h (term t 1) (-(compact t n)) (fun E => by
      rw [atEnergy,term_eq,one_mul,CompactlySupportedContinuousMap.neg_apply,← sub_eq_add_neg]
      exact sub_nonneg.mpr (upper t n E))
    simp only [term_eq,one_mul,CompactlySupportedContinuousMap.neg_apply,integral_neg,← sub_eq_add_neg] at k
    exact sub_nonneg.mp k
  have l (n : ℕ) : F t - small t n * F (halfTime t) ≤ ∫ E, compact t n E ∂μ := by
    have k := h (term (halfTime t) (small t n) - term t 1) (compact t n) (fun E => by
      rw [map_sub,atEnergy,term_eq,term_eq,one_mul]
      change 0 ≤ small t n * cost (halfTime t) E - cost t E + compact t n E
      linarith only [lower t n E])
    rw [map_sub,term_eq,term_eq,one_mul] at k
    linarith only [k]
  have v := integrable_limit (G := fun n => ⇑(compact t n)) (fun _ => integrable _)
    (fun n => ae_of_all _ (nonneg t n)) u (ae_of_all _ (pointwise t))
  have d := tendsto_integral_of_dominated_convergence (F := fun n => ⇑(compact t n)) (cost t)
    (fun n => (compact t n).continuous.aestronglyMeasurable) v
    (fun n => ae_of_all _ (fun E => by
      rw [Real.norm_of_nonneg (nonneg t n E)]
      exact upper t n E)) (ae_of_all _ (pointwise t))
  have q := ((small_limit t).mul_const (F (halfTime t))).const_sub (F t)
  rw [zero_mul,sub_zero] at q
  exact ⟨v,tendsto_nhds_unique
    (tendsto_of_tendsto_of_tendsto_of_le_of_le q tendsto_const_nhds l u) d⟩

theorem represent (p : Positive F) : ∃ μ, Represents F μ := by
  obtain ⟨μ,_,h⟩ := recover p
  have m : Measurable (fun E : ℝ => |E|) := by fun_prop
  refine ⟨μ.map (fun E => |E|),?_,fun t a => ?_,fun t a => ?_⟩
  · exact (ae_map_iff m.aemeasurable measurableSet_Ici).mpr (ae_of_all _ abs_nonneg)
  · exact (integrable_map_measure (by fun_prop) m.aemeasurable).mpr
      (h ⟨t,a⟩).1
  rw [integral_map m.aemeasurable (by fun_prop)]
  exact (h ⟨t,a⟩).2

end
end Theory.LaplaceTests
