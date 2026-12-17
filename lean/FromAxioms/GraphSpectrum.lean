import FromAxioms.GraphCompression
import FromAxioms.VectorMeasure

/-!
# A single scalar spectral measure for every graph scale

For C the compression at scale one, the squared projection divided
by r is the expectation of C/(1+(r-1)C). The scalar kernel stays
continuous at both ends of the closed interval [0,1].
-/

namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {M : Algebra H} {r : Param}

namespace ModularSpectrum

abbrev Space (M : Algebra H) (a x : H) := ↥(spectrum ℂ (compression M a x))

abbrev calcOp (M : Algebra H) (a x : H) :=
  cfcHom (R:=ℂ) (compression_positive M a x).isSelfAdjoint.isStarNormal

abbrev coord (M : Algebra H) (a x : H) : C(Space M a x,ℂ) :=
  (ContinuousMap.id ℂ).restrict (spectrum ℂ (compression M a x))

abbrev law (M : Algebra H) (a x : H) := VectorMeasure.law (calcOp M a x) x

def value (z : Space M a x) : ℝ := z.val.re

theorem cont_value (M : Algebra H) (a x : H) :
    Continuous (value : Space M a x → ℝ) := Complex.continuous_re.comp continuous_subtype_val

theorem real_coord (z : Space M a x) : coord M a x z = ↑(value z) :=
  (compression_positive M a x).isSelfAdjoint.mem_spectrum_eq_re z.property

theorem bounds (z : Space M a x) : 0 ≤ value z ∧ value z ≤ 1 := by
  have : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with hs|hs
    · have k : (spectrum ℂ (compression M a x)).Nonempty := ⟨z,z.property⟩
      rw [spectrum.of_subsingleton] at k
      exact (Set.not_nonempty_empty k).elim
    exact hs
  have h : (value z) ∈ spectrum ℝ (compression M a x) := by
    apply (spectrum.algebraMap_mem_iff ℂ).mp
    change (↑(value z) : ℂ) ∈ _
    rw [← real_coord]
    exact z.property
  exact ⟨SpectrumRestricts.nnreal_iff.mp (compression_positive M a x).spectrumRestricts _ h,
    (Complex.re_le_norm _).trans ((spectrum.norm_le_norm_of_mem z.property).trans
      (compression_norm M a x))⟩

theorem mass (M : Algebra H) (a x : H) :
    (law M a x).real univ = ‖x‖^2 := by
  have e := VectorMeasure.integral_real (calcOp M a x) x 1
  have hn : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  simpa only [ContinuousMap.one_apply,Complex.one_re,integral_const,smul_eq_mul,mul_one,
    map_one,one_apply_eq_self,hn] using e

def kernel (r : Param) (t : ℝ) := t / (1+((r:ℝ)-1)*t)

theorem denom (r : Param) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    0 < 1+((r:ℝ)-1)*t := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  nlinarith [ht.2,mul_pos r.property h]

theorem kernel_bounds (r : Param) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ kernel r t ∧ (r:ℝ)*kernel r t ≤ 1 := by
  refine ⟨div_nonneg ht.1 (denom r ht).le,?_⟩
  rw [kernel,← mul_div_assoc,div_le_iff₀ (denom r ht)]
  linarith [ht.2]

def inverse (M : Algebra H) (a x : H) (r : Param) : C(Space M a x,ℂ) :=
  ⟨fun z => ↑((1+((r:ℝ)-1)*value z)⁻¹),
    Complex.continuous_ofReal.comp ((continuous_const.add
      (continuous_const.mul (cont_value M a x))).inv₀ (fun z => (denom r (bounds z)).ne'))⟩

theorem inverse_identity (M : Algebra H) (a x : H) (r : Param) :
    (1 + (↑((r:ℝ)-1) : ℂ) • coord M a x) * inverse M a x r = 1 := by
  ext z : 1
  rw [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,smul_eq_mul,real_coord]
  change (1 + _ * _) * (↑((1+((r:ℝ)-1)*value z)⁻¹) : ℂ) = 1
  rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,
    mul_inv_cancel₀ (denom r (bounds z)).ne']

theorem inverse_apply (M : Algebra H) (a x u : H) (r : Param) :
    let v := calcOp M a x (inverse M a x r) u
    v + ((r:ℝ)-1) • compression M a x v = u := by
  have e := congrArg (fun f => calcOp M a x f u) (inverse_identity M a x r)
  unfold calcOp coord at *
  simp only [map_mul,map_add,map_smul,map_one,cfcHom_id,mul_apply_eq_comp,add_apply,
    smul_apply,one_apply_eq_self,Complex.coe_smul] at e
  exact e

theorem integrable_kernel (M : Algebra H) (a x : H) (r : Param) :
    Integrable (fun z => kernel r (value z)) (law M a x) :=
  ((cont_value M a x).div (continuous_const.add (continuous_const.mul (cont_value M a x)))
    fun z => (denom r (bounds z)).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem resolvent (M : Algebra H) (a x : H) (r : Param) :
    ∫ z, kernel r (value z) ∂law M a x =
      ‖(plane M a x r).starProjection (vec x 0)‖^2/(r:ℝ) := by
  let v := calcOp M a x (inverse M a x r) x
  have e : compression M (Real.sqrt r • a) x x = (r:ℝ) • compression M a x v := by
    have h := resolvent_eq M a x v r
    rw [show v + ((r:ℝ)-1) • compression M a x v = x from inverse_apply M a x x r] at h
    exact h
  have k (z : Space M a x) : kernel r (value z) = ((coord M a x * inverse M a x r) z).re := by
    rw [ContinuousMap.mul_apply,real_coord]
    change _ = ((↑(value z) : ℂ) * ↑((1+((r:ℝ)-1)*value z)⁻¹)).re
    rw [← Complex.ofReal_mul,Complex.ofReal_re,kernel,div_eq_mul_inv]
  simp_rw [k]
  rw [VectorMeasure.integral_real,map_mul,mul_apply_eq_comp]
  change (⟪x,calcOp M a x (coord M a x) v⟫_ℂ).re =
    ‖(graph M (Real.sqrt r • a) x).starProjection (vec x 0)‖^2/(r:ℝ)
  rw [← compression_sq,e,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,← inner_conj_symm (compression M a x v) x,Complex.conj_re,
    mul_div_cancel_left₀ _ r.property.ne']
  unfold calcOp coord
  rw [cfcHom_id]

end ModularSpectrum

end
end FromAxioms.RelativeGraph
