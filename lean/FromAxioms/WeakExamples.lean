import FromAxioms.WeakProfile
import FromAxioms.WeakShear

/-!
# Tests of the two-derivative theorem

The first symbol has a unit zero-mass pole and a unit massive correction
in the static shear channel. Its leading operator is nonreciprocal.
The second symbol starts at fourth order despite being smooth, conserved
and frame covariant. It fails the spectral test.
-/
namespace FromAxioms.WeakField.Examples
noncomputable section
open Matrix Forces VariationalResponse Filter Topology MeasureTheory

def factor (z : ℝ) := (1+z)/(1+2*z)
def twoMass := profile 1 0 factor
def masses : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

theorem smooth : ContDiffAt ℝ 4 factor 0 := by
  unfold factor
  fun_prop (disch := norm_num)

theorem regular : Regular twoMass := regular_profile _ _ smooth

theorem space_sq (t : ℝ) : ksq (t • spatial) = t^2 := by
  simp [spatial, ksq_eq, vec4_2, vec4_3, sq]

theorem shear (f : ℝ → ℝ) (t : ℝ) :
    profile 1 0 f (t • spatial) tH12 = (f (t^2) * t^2) • tH12 := by
  have he : family 1 0 spatial tH12 = tH12 := by
    change candidate 1 (-1) 0 (-0) 1 spatial tH12 = tH12
    funext i j
    have hz (l : Fin 4) : ![(0:ℝ),0,0,0] l = 0 := by fin_cases l <;> rfl
    simp [hz, candidate, contract, contract2, Fin.sum_univ_four, tH12, spatial, ksq_eq, vec4_2, vec4_3]
  have hd : family 1 0 (t • spatial) tH12 = t^2 • family 1 0 spatial tH12 :=
    funext fun i => funext fun j => PremiseLinks.candidate_two_derivatives _ _ _ _ _ t spatial tH12 i j
  rw [profile, _root_.smul_apply, space_sq, hd, he, smul_smul]

theorem static_green (t : ℝ) : green masses t = (t^2)⁻¹ + (t^2+1)⁻¹ := by
  rw [green, masses, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp

theorem spectral : SpectralTest twoMass masses := by
  refine ⟨(integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  refine ⟨green masses t • tH12, fun m => (t^2 + m^2)⁻¹, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Pi.smul_apply, tH12_symm i j]
  · rw [map_smul, twoMass, shear, smul_smul, static_green]
    have hi : ((t^2)⁻¹ + (t^2+1)⁻¹) * (factor (t^2) * t^2) = 1 := by
      unfold factor
      field_simp
      ring
    rw [hi, one_smul]
  · exact ae_of_all _ fun m => mul_inv_cancel₀ (by positivity)
  · simp [green, tH12, vec4_2]

theorem correction (t : ℝ) : stiffness twoMass t - t^2 = -t^4 / (1+2*t^2) := by
  rw [stiffness, twoMass, shear]
  change factor (t^2) * t^2 * 1 - t^2 = _
  unfold factor
  field_simp
  ring


theorem profile_leading {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) (k : Vec)
    {h : Field} (hh : Sym h) :
    leading (profile 1 0 f) k h = f 0 • family 1 0 k h := by
  have H := regular_profile 1 0 hf
  have ha : Continuous (fun A : Op => A h) := by fun_prop
  have hg : Continuous ksq := by
    change Continuous (fun x : Vec => ∑ i, sgn i * x i * x i)
    fun_prop
  have ht : Tendsto (fun t : ℝ => ksq (t • k)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, show ksq 0 = 0 by simp [ksq]] using
      (hg.tendsto _).comp (ray_zero k)
  rw [← H.leading_term k hh]
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.tendsto _).comp (H.limit k))
    ((hf.continuousAt.tendsto.comp ht).smul (tendsto_const_nhds (x := family 1 0 k h))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hd : family 1 0 (t • k) h = t^2 • family 1 0 k h :=
    funext fun i => funext fun j => PremiseLinks.candidate_two_derivatives _ _ _ _ _ t k h i j
  simp only [Function.comp_apply, quotient, _root_.smul_apply, _root_.sub_apply,
    H.constant hh, sub_zero]
  rw [profile, _root_.smul_apply, hd, smul_comm (f _), inv_smul_smul₀ (by positivity : t^2 ≠ 0)]

/-- The spectral test for derivative order does not force reciprocity. -/
theorem nonreciprocal :
    let a := shearCoeff twoMass
    let c := traceCoeff twoMass
    ¬ Reciprocity.Reciprocal a (-a) c (-c) a := by
  have he (k : Vec) (h : Field) (hh : Sym h) :
      leading twoMass k h = candidate 1 (-1) 0 0 1 k h := by
    rw [twoMass, profile_leading smooth k hh, show factor 0 = 1 by norm_num [factor], one_smul]
    change candidate 1 (-1) 0 (-0) 1 k h = _
    rw [neg_zero]
  dsimp only
  intro hr
  apply Reciprocity.conserved_not_reciprocal
  intro k h u hh hu
  rw [← he _ _ hh, ← he _ _ hu]
  exact hr k h u hh hu

def quartic := profile 1 0 id

theorem fourth_order : Regular quartic ∧
    (∀ t, stiffness quartic t = t^4) ∧ ¬ ∃ μ, SpectralTest quartic μ := by
  have hr : Regular quartic := regular_profile _ _ contDiffAt_id
  refine ⟨hr, fun t => ?_, ?_⟩
  · rw [stiffness, quartic, shear]
    change t^2 * t^2 * 1 = t^4
    ring
  · rintro ⟨μ,hs⟩
    have he := shear_test quartic
    rw [quartic, profile_leading contDiffAt_id _ tH12_symm, id_eq, zero_smul] at he
    exact (positive hr hs).1.ne he

end
end FromAxioms.WeakField.Examples
