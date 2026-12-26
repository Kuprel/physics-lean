import math.PhaseMoments

/-!
# The support of all continuous observations

Two compact probability spaces need not have the same underlying
points. If their maps into a common compact Hausdorff space have
equal continuous expectations, full support forces equal images.
-/
namespace Theory.PhaseMoments
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

variable {X Y Z : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [CompactSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
  (ν : Measure Y) [IsProbabilityMeasure ν] (v : C(X,Z)) (w : C(Y,Z))

omit [CompactSpace Z] in
theorem integrable (f : C(Z,ℂ)) : Integrable (fun x => f (v x)) μ :=
  (f.continuous.comp v.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def expect : C(Z,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : C(Z,ℂ) => ∫ x, f (v x) ∂μ
      map_add' := fun f g => integral_add (integrable μ v f) (integrable μ v g)
      map_smul' := fun c f => integral_smul c (fun x => f (v x)) }
    1 (by
      intro f
      rw [one_mul]
      simpa using norm_integral_le_of_norm_le_const
        (Eventually.of_forall (f := ae μ) fun x => f.norm_coe_le_norm (v x)))

variable {μ ν v w}

theorem real_expect (a : expect μ v = expect ν w) (f : C(Z,ℝ)) :
    ∫ x, f (v x) ∂μ = ∫ y, f (w y) ∂ν := by
  have h := DFunLike.congr_fun a (⟨fun z => (f z : ℂ),
    Complex.continuous_ofReal.comp f.continuous⟩ : C(Z,ℂ))
  change (∫ x, (f (v x) : ℂ) ∂μ) = (∫ y, (f (w y) : ℂ) ∂ν) at h
  rw [integral_complex_ofReal,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem image_subset [T2Space Z] [μ.IsOpenPosMeasure]
    (a : expect μ v = expect ν w) : range v ⊆ range w := by
  rintro _ ⟨x,rfl⟩
  by_contra n
  obtain ⟨f,l,r,b⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range w.continuous).isClosed (isClosed_singleton (x := v x))
    (disjoint_singleton_right.mpr n)
  have p : 0 < ∫ t, f (v t) ∂μ :=
    (f.continuous.comp v.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := x) (HasCompactSupport.of_compactSpace _) (fun _ => (b _).1)
      (by exact (show f (v x) = 1 from r (mem_singleton _)).trans_ne one_ne_zero)
  have z (y : Y) : f (w y) = 0 := l (mem_range_self y)
  rw [real_expect a f] at p
  simp [z] at p

theorem expectations {ι : Type} (z : ι → C(Z,ℂ))
    (sep : ∀ x y : Z, (∀ i, z i x = z i y) → x = y)
    (h : ∀ p, expect μ v (product z p) = expect ν w (product z p)) :
    expect μ v = expect ν w := by
  apply ContinuousLinearMap.ext
  intro f
  apply closure_minimal (s := (polynomials z : Set C(Z,ℂ))) _
    (isClosed_eq (expect μ v).continuous (expect ν w).continuous) (dense z sep f)
  intro g e
  change g ∈ polynomials z at e
  change expect μ v g = expect ν w g
  induction e using Submodule.span_induction with
  | mem _ e => obtain ⟨p,rfl⟩ := e; exact h p
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ _ a => rw [map_smul,map_smul,a]

end
end Theory.PhaseMoments
