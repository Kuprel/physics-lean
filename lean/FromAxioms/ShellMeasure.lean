import FromAxioms.BorelFrames
import FromAxioms.LightMeasure

/-!
# The invariant Borel measures on the two momentum shells

Push the spatial density d³p/E onto the shell. A change of variables
for nonnegative functions proves equality of measures even for infinite
sets, hence also preservation of null sets in either direction.
-/

namespace FromAxioms.ShellMeasure
open MeasureTheory Wigner SpinFrame BorelFrames
open scoped ENNReal
noncomputable section

abbrev Spatial := Fin 3 → ℝ
variable {m : ℝ}

theorem energy_cont (m : ℝ) : Continuous (energyOf m) := by
  unfold energyOf
  fun_prop

theorem shell_cont (hm : 0 < m) : Continuous (shellPoint hm) := by
  apply shell_continuous.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · exact energy_cont m
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem light_measurable : Measurable LightMeasure.point := by
  classical
  apply (measurable_comap_iff (g := @Shell.momentum 0)).mpr
  have e : Shell.momentum ∘ LightMeasure.point = fun v =>
      if v ∈ LightMeasure.domain then ![energyOf 0 v,v 0,v 1,v 2] else lightRay.momentum := by
    funext v
    by_cases h : v ∈ LightMeasure.domain
    · simp only [Function.comp_apply,LightMeasure.coordinates h,if_pos h]
    · simp [LightMeasure.point,h]
  rw [e]
  refine Measurable.ite LightMeasure.measurable (Continuous.measurable ?_) measurable_const
  apply continuous_pi
  intro i
  fin_cases i
  · exact energy_cont 0
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

def density (m : ℝ) (v : Spatial) := ENNReal.ofReal (energyOf m v)⁻¹

theorem density_measurable (m : ℝ) : Measurable (density m) :=
  ENNReal.measurable_ofReal.comp (energy_cont m).measurable.inv

def measure (s : Set Spatial) (P : Spatial → Shell m) : Measure (Shell m) :=
  ((volume.restrict s).withDensity (density m)).map P

instance (s : Set Spatial) (P : Spatial → Shell m) : SFinite (measure s P) := by
  unfold measure
  infer_instance

theorem formula (s : Set Spatial) {P : Spatial → Shell m} (hP : Measurable P)
    {f : Shell m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂measure s P = ∫⁻ v in s, density m v * f (P v) := by
  rw [measure,lintegral_map hf hP,lintegral_withDensity_eq_lintegral_mul _
    (density_measurable m) (show Measurable (fun v => f (P v)) from hf.comp hP)]
  rfl

theorem preserves {s : Set Spatial} (hs : MeasurableSet s)
    {P : Spatial → Shell m} (hP : Measurable P) (A : Spinor) (F : Spatial → Spatial)
    (inj : Set.InjOn F s) (onto : F '' s = s)
    (moves : ∀ v ∈ s, P (F v) = A • P v)
    (pos : ∀ v ∈ s, 0 < energyOf m v)
    (jac : ∀ v ∈ s, HasFDerivAt F (fderiv ℝ F v) v ∧
      |(fderiv ℝ F v).det| = energyOf m (F v) / energyOf m v) :
    MeasurePreserving (fun p => A • p) (measure s P) (measure s P) := by
  have ha : Measurable (fun p : Shell m => A • p) :=
    (continuous_action.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨ha,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf ha,formula s hP (show Measurable (fun p : Shell m => f (A • p)) from hf.comp ha),formula s hP hf]
  have e := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun v h => (jac v h).1.hasFDerivWithinAt) inj (fun v => density m v * f (P v))
  rw [onto] at e
  rw [e]
  apply setLIntegral_congr_fun hs
  intro v hv
  have a := pos v hv
  have b := pos (F v) (onto ▸ Set.mem_image_of_mem F hv)
  simp only [density,(jac v hv).2,moves v hv,← mul_assoc,
    ← ENNReal.ofReal_mul (div_pos b a).le]
  rw [show energyOf m (F v) / energyOf m v * (energyOf m (F v))⁻¹ =
    (energyOf m v)⁻¹ by field_simp]

abbrev massive (hm : 0 < m) := measure Set.univ (shellPoint hm)
abbrev light := measure LightMeasure.domain LightMeasure.point

theorem massive_invariant (hm : 0 < m) (A : Spinor) :
    MeasurePreserving (fun p => A • p) (massive hm) (massive hm) := by
  let M := (project A).1
  apply preserves MeasurableSet.univ (shell_cont hm).measurable A (shellFlow hm M)
    (shellFlow_injective hm M).injOn
    (by rw [Set.image_univ,(shellFlow_surjective hm M).range_eq])
    (fun v _ => shellPoint_shellFlow hm M v) (fun v _ => energyOf_pos hm v)
  intro v _
  obtain ⟨L,d,e⟩ := shellFlow_jacobian hm M v
  rw [d.fderiv]
  exact ⟨d,e⟩

theorem light_invariant (A : Spinor) :
    MeasurePreserving (fun p => A • p) light light :=
  preserves LightMeasure.measurable light_measurable A (LightMeasure.flow (project A).1)
    (LightMeasure.injective _) (LightMeasure.image _) (fun _ h => LightMeasure.moves _ h)
    (fun _ h => h) (fun _ h => LightMeasure.jacobian _ h)

end
end FromAxioms.ShellMeasure
