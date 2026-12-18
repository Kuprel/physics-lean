import math.WilsonPurity

/-!
# Four independent interiors with four shared boundaries

Sample four boundary configurations and four independent interiors.
For a compact group, any continuous surjective homomorphism which
assembles these inputs pushes the product Haar law to the original
law. Closing the four kernels agrees with integrating over the
original configurations, including a reorientation of the two
backward interiors.
-/

set_option autoImplicit false

namespace Theory.WilsonGluing
open WilsonPurity Set MeasureTheory ComplexConjugate
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

section
abbrev Four (X : Type) := (X × X) × (X × X)
abbrev Eight (X : Type) := Four X × Four X

def fourLaw := (μ.prod μ).prod (μ.prod μ)
def eightLaw := (fourLaw μ).prod (fourLaw μ)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (fourLaw μ) := by
  unfold fourLaw
  infer_instance

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (eightLaw μ) := by
  unfold eightLaw
  infer_instance

variable [Group X] [IsTopologicalGroup X] [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem preserve {W : Eight X →* X} (c : Continuous W) (s : Function.Surjective W) :
    MeasurePreserving W (eightLaw μ) μ := by
  unfold eightLaw fourLaw
  have h : (μ.prod μ).IsHaarMeasure := Measure.prod.instIsHaarMeasure μ μ
  have i : ((μ.prod μ).prod (μ.prod μ)).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  have e : (((μ.prod μ).prod (μ.prod μ)).prod ((μ.prod μ).prod (μ.prod μ))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  exact MonoidHom.measurePreserving c s (by rw [measure_univ,measure_univ])

end

theorem compact_int {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℂ} (h : Continuous f) :
    Integrable f ν := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avg {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {f : Y → X → ℂ} (h : Continuous f.uncurry) :
    Continuous (fun x => ∫ t, f x t ∂μ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ

theorem integrate_eight {f : Eight X → ℂ} (hf : Continuous f) :
    (∫ w, f w ∂eightLaw μ) =
      ∫ p, ∫ q, ∫ z, f ((p,q),z) ∂fourLaw μ ∂μ.prod μ ∂μ.prod μ := by
  have : IsFiniteMeasure (fourLaw μ) := by unfold fourLaw; infer_instance
  unfold eightLaw
  rw [integral_prod _ (compact_int hf)]
  have h : Continuous (fun y => ∫ z, f (y,z) ∂fourLaw μ) := by
    unfold fourLaw
    exact avg _ (f := fun y z => f (y,z)) hf
  unfold fourLaw at h ⊢
  exact integral_prod _ (compact_int h)

def sheet (J : C((X × X) × X,X)) (a : C(X,ℂ)) : Sheet X :=
  ⟨fun p => ∫ z, a (J (p,z)) ∂μ,avg μ (f := fun p z => a (J (p,z))) (a.continuous.comp J.continuous)⟩

theorem sheet_apply (J : C((X × X) × X,X)) (a : C(X,ℂ)) (p : X × X) :
    sheet μ J a p = ∫ z, a (J (p,z)) ∂μ := rfl

theorem pair_sheet (J : C((X × X) × X,X)) (v : X → X) (m : MeasurePreserving v μ μ)
    (a b : C(X,ℂ)) (x y z : X) :
    sheet μ J a (x,z) * conj (sheet μ J b (y,z)) =
      ∫ t, a (J ((x,z),t.1)) * conj (b (J ((y,z),v t.2))) ∂μ.prod μ := by
  have i := integral_map (μ := μ) m.measurable.aemeasurable
    (show Continuous (fun t => b (J ((y,z),t))) by fun_prop).aestronglyMeasurable
  rw [m.map_eq] at i
  rw [sheet_apply,sheet_apply,i,← integral_conj]
  exact (integral_prod_mul (μ := μ) (ν := μ)
    (fun t => a (J ((x,z),t))) (fun t => conj (b (J ((y,z),v t))))).symm

theorem cycle_sheet (J : C((X × X) × X,X)) (v : X → X) (m : MeasurePreserving v μ μ)
    (a b c d : C(X,ℂ)) :
    cycle μ (sheet μ J a) (sheet μ J b) (sheet μ J c) (sheet μ J d) =
      ∫ p, ∫ q, ∫ z,
        (a (J ((p.1,q.1),z.1.1)) * conj (b (J ((p.2,q.1),v z.1.2)))) *
        (c (J ((p.2,q.2),z.2.1)) * conj (d (J ((p.1,q.2),v z.2.2))))
      ∂fourLaw μ ∂μ.prod μ ∂μ.prod μ := by
  rw [cycle_eq]
  apply integral_congr_ae
  filter_upwards with p
  apply integral_congr_ae
  filter_upwards with q
  rw [map_mul,starRingEnd_self_apply,mul_comm (conj (sheet μ J d _)) (sheet μ J c _),
    pair_sheet μ J v m,pair_sheet μ J v m,← integral_prod_mul]
  rfl

/-- Integration over the walls and interiors recovers the original integral
when assembly has the original law. -/
theorem close_cycle (J : C((X × X) × X,X)) (v : X → X) (m : MeasurePreserving v μ μ)
    (W : Eight X → X) (r : MeasurePreserving W (eightLaw μ) μ) (u : Continuous W)
    (a b c d H : C(X,ℂ))
    (e : ∀ (p q : X × X) (z : Four X), H (W ((p,q),z)) =
      (a (J ((p.1,q.1),z.1.1)) * conj (b (J ((p.2,q.1),v z.1.2)))) *
      (c (J ((p.2,q.2),z.2.1)) * conj (d (J ((p.1,q.2),v z.2.2))))) :
    cycle μ (sheet μ J a) (sheet μ J b) (sheet μ J c) (sheet μ J d) = ∫ x, H x ∂μ := by
  have eq := integral_map (μ := eightLaw μ) r.measurable.aemeasurable
    H.continuous.aestronglyMeasurable
  rw [r.map_eq] at eq
  rw [cycle_sheet μ J v m,eq,integrate_eight μ (f := fun w => H (W w)) (H.continuous.comp u)]
  simp only [e]

theorem square_bound_sub (a b : Sheet X) :
    squareSize μ (a-b) ≤ 2 * (squareSize μ a + squareSize μ b) := by
  have j (f : Sheet X) : Integrable (fun p => ‖f p‖^2) (μ.prod μ) :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold squareSize
  rw [← integral_add (j a) (j b),← integral_const_mul]
  apply integral_mono (j _) (((j a).add (j b)).const_mul _)
  intro p
  simp only [ContinuousMap.sub_apply,Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a p) (b p)) 2).trans
    (by nlinarith [sq_nonneg (‖a p‖ - ‖b p‖)])

theorem fourth_bound_sub (a b : Sheet X) :
    fourth μ (a-b) ≤ 8 * (fourth μ a + fourth μ b) := by
  have e (f g : Sheet X) : 2 * squareSize μ (glue μ f g) ≤ fourth μ f + fourth μ g := by
    have u := glue_bound μ f g
    apply le_of_sq_le_sq _ (add_nonneg (fourth_nonneg μ f) (fourth_nonneg μ g))
    linarith only [u,sq_nonneg (fourth μ f - fourth μ g)]
  rw [fourth,glue_sub_left,glue_sub_right,glue_sub_right]
  apply (square_bound_sub μ _ _).trans
  have r := square_bound_sub μ (glue μ a a) (glue μ a b)
  have t := square_bound_sub μ (glue μ b a) (glue μ b b)
  change _ ≤ 2 * (fourth μ a + _) at r
  change _ ≤ 2 * (_ + fourth μ b) at t
  linarith only [r,t,e a b,e b a]

theorem sheet_sub (J : C((X × X) × X,X)) (a b : C(X,ℂ)) :
    sheet μ J (a-b) = sheet μ J a - sheet μ J b := by
  apply ContinuousMap.ext
  intro p
  simp only [sheet_apply,ContinuousMap.sub_apply]
  exact integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))

end
end Theory.WilsonGluing
