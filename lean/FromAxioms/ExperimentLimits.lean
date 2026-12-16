import FromAxioms.ScalarControls
import FromAxioms.ProbeModels
import FromAxioms.VacuumCurvature

/-!
# Limits of the experimental implications

These counterexamples concern particular proposed inferences. The same
nonzero scalar source passes all the energy and calibration tests but
cannot be assigned an unbalanced boost weight. Undisturbing operations
can fail to supply a pulse. A minimum need not be smooth, and even full
invariance of the Lorentz norm does not exclude higher derivatives.
-/
namespace FromAxioms.ExperimentLimits
open Filter Topology LaboratoryLimit LaboratoryCluster WindowTests WindowBoost
  ScalarLaboratory ScalarControls LabInterference MatrixLabs Reconstruction
  PulseStatistics LorentzSpectrum
noncomputable section

theorem weight (P : Samples (observed dynamics) ℂ) (a b : ℕ) :
    WindowTests.slope (counter matrixRules P) a b ↔ a = b := by
  have zero (t : ℝ) (g : Window) : move t g 0 = g 0 := by
    change g (change (Real.exp t) 0) = g 0
    simp [change,SpectralBoost.boost]
    rfl
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := cutoff (f := fun _ => 1) continuous_const (fun _ => zero_le_one)
    have hle : dist (0:ℝ) ((a:ℝ)-b) ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hp
      obtain ⟨t,ht⟩ := (h (u 0) ε hp).exists
      obtain ⟨k,hk⟩ := ht.exists
      change dist (t⁻¹ * (move t (u 0) 0 - u 0 0)) (((a:ℝ)-b) * u 0 0) ≤ ε at hk
      simpa only [zero,hu,sub_self,mul_zero,mul_one,zero_add] using hk
    have he := sub_eq_zero.mp (dist_le_zero.mp hle).symm
    exact_mod_cast he
  · rintro rfl g ε hp
    exact Eventually.of_forall fun t => Eventually.of_forall fun k => by
      change dist (t⁻¹ * (move t g 0 - g 0)) (((a:ℝ)-a) * g 0) ≤ ε
      simpa only [zero,sub_self,mul_zero,zero_mul,dist_self] using hp.le

theorem energy_and_calibration :
    ∃ P : Samples (observed dynamics) ℂ,
      (∀ d, FiniteHistoryTests.run histories matrixRules P d) ∧
      negative (counter matrixRules P) ∧ WindowTests.tail (counter matrixRules P) ∧
      (∀ f, calibrated (counter matrixRules P) (source f) (fun p => ‖fourier f p‖^2)) ∧
      WindowTests.slope (counter matrixRules P) 0 0 ∧
      ¬ WindowTests.slope (counter matrixRules P) 1 0 := by
  obtain ⟨P⟩ := samples matrixRules
  exact ⟨P,energy _ _,ScalarLaboratory.dark _ _,ScalarLaboratory.tail _ _,
    ScalarLaboratory.compare _ _,near _ _,fun h => one_ne_zero ((weight P 1 0).mp h)⟩

/-- S2 tests of available operations do not require an apparatus to
implement any particular nonzero generator. -/
theorem restricted_controls :
    let S : Gates ℂ := {LinearEquiv.refl ℂ ℂ}
    (∀ U ∈ S, preserves U) ∧
    (∀ D : Port (observed dynamics 2), ∀ U ∈ S, ∀ V ∈ S, LabInterference.independent D U V) ∧
    ¬ pulse S (Complex.I • (LinearMap.id : Module.End ℂ ℂ)) := by
  intro S
  have trivial (U : ℂ ≃ₗ[ℂ] ℂ) (h : U ∈ S) : U = LinearEquiv.refl ℂ ℂ := h
  refine ⟨fun U hu => ?_,fun D U hu V _ => ?_,?_⟩
  · rw [trivial U hu]
    exact fun _ _ => rfl
  · rw [trivial U hu]
    exact ScalarControls.independent D ⟨1,norm_one,fun _ => (one_smul ℂ _).symm⟩
  · rintro ⟨U,hU,_,hd⟩
    have h := hd 1 1
    have he (t : ℝ) := trivial _ (hU t)
    simp only [he,LinearEquiv.refl_apply] at h
    have bad := h.unique (hasDerivAt_const _ (inner ℂ (1:ℂ) 1))
    simp at bad

theorem minimum_without_smoothness :
    VacuumCurvature.vacuum (abs : ℝ → ℝ) ∧ ¬ ContDiff ℝ 2 (abs : ℝ → ℝ) := by
  refine ⟨fun x => by simp,fun h => ?_⟩
  exact not_differentiableAt_abs_zero (h.differentiable (by norm_num) 0)

def invariant (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) := t^2 - ‖p‖^2

/-- Even fixing the first derivative in squared momentum leaves
higher-order coefficients free. -/
theorem higher_order :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ HasDerivAt f 1 0 ∧
      (∀ t p u q, invariant t p = invariant u q → f (invariant t p) = f (invariant u q)) ∧
      (∀ t p, 0 ≤ invariant t p → 0 ≤ f (invariant t p)) ∧
      f (invariant 1 0) ≠ invariant 1 0 := by
  refine ⟨fun z => z + z^2,by norm_num,?_,fun _ _ _ _ h => by rw [h],
    fun _ _ h => add_nonneg h (sq_nonneg _),by norm_num [invariant]⟩
  simpa using! (hasDerivAt_id' (0:ℝ)).add ((hasDerivAt_id' (0:ℝ)).fun_pow 2)

end
end FromAxioms.ExperimentLimits
