import FromAxioms.HorizonConnection

/-!
# Area theorem for a regular future horizon

Use the smooth part of the horizon with future-complete affine generator
flow. Center an orthonormal cut chart at each label. The measure μ is the
area of the reference cuts in these coordinates. These cuts can be
chosen patch by patch, for example the earlier cut on its generators
and the later cut on new generators. The area measure of a transported
cut is constructed using the pullback metric of the actual cut map.

The hypotheses allow the earlier label set to be any measurable set.
No optical regularity between the cuts is needed on the newly entering
part. The estimate applies to infinite areas as well as finite ones.
-/
namespace FromAxioms.HorizonCuts
open MeasureTheory Set
noncomputable section
variable {X E : Type*} [MeasurableSpace X] [AddCommGroup E]
    (μ : Measure X) (F : X → SmoothFlow)

def cutArea (a : X → Transverse → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (Real.sqrt ((F x).induced (a x)).det))

theorem reference_area : cutArea μ F (fun _ _ => 0) = μ := by
  have e (x : X) : ENNReal.ofReal (Real.sqrt ((F x).induced (fun _ => 0)).det) = 1 := by
    rw [(F x).area_element (differentiableAt_const _) le_rfl,(F x).initial]
    simp
  unfold cutArea
  simp only [e]
  ext s hs
  rw [withDensity_apply _ hs,lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- A later cut has at least the area of the initial cut plus the full
area carried by generators entering after the initial cut. -/
theorem area_theorem (a b : X → Transverse → ℝ) (A B : Set X)
    (meas : MeasurableSet A) (survive : A ⊆ B)
    (ha : ∀ x ∈ A, DifferentiableAt ℝ (a x) 0)
    (hb : ∀ x ∈ A, DifferentiableAt ℝ (b x) 0)
    (ht : ∀ x ∈ A, 0 ≤ a x 0) (order : ∀ x ∈ A, a x 0 ≤ b x 0)
    (G : ∀ x ∈ A, OpticalData (F x) E)
    (ric : ∀ x, ∀ hx : x ∈ A, ∀ t, 0 ≤ t → 0 ≤ ((G x hx).K t).trace) :
    cutArea μ F a A + cutArea μ F b (B \ A) ≤ cutArea μ F b B := by
  have h : cutArea μ F a A ≤ cutArea μ F b A := by
    rw [cutArea,cutArea,withDensity_apply _ meas,withDensity_apply _ meas]
    apply setLIntegral_mono' meas
    intro x hx
    exact ENNReal.ofReal_le_ofReal ((G x hx).compare (ric x hx)
      (ha x hx) (hb x hx) (ht x hx) (order x hx))
  have e := measure_inter_add_sdiff (μ:=cutArea μ F b) B meas
  rw [inter_eq_self_of_subset_right survive] at e
  exact (add_le_add_left h _).trans_eq e

theorem nondecrease (b : X → Transverse → ℝ) (A B : Set X)
    (meas : MeasurableSet A) (survive : A ⊆ B)
    (hb : ∀ x ∈ A, DifferentiableAt ℝ (b x) 0)
    (ht : ∀ x ∈ A, 0 ≤ b x 0)
    (G : ∀ x ∈ A, OpticalData (F x) E)
    (ric : ∀ x, ∀ hx : x ∈ A, ∀ t, 0 ≤ t → 0 ≤ ((G x hx).K t).trace) :
    μ A ≤ cutArea μ F b B := by
  have e := area_theorem μ F (fun _ _ => 0) b A B meas survive
    (fun _ _ => differentiableAt_const _) hb (fun _ _ => le_rfl) ht G ric
  rw [reference_area] at e
  exact (le_add_right le_rfl).trans e
end
end FromAxioms.HorizonCuts
