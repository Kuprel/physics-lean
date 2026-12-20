import math.EuclideanWordTime

/-!
# A common complex functional calculus for varying Hilbert spaces
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Complex
open scoped InnerProductSpace

abbrev ComplexBand := C(Band,ℂ)

def lift (f : FunctionOnBand) : ComplexBand :=
  ⟨fun z => f z, continuous_ofReal.comp f.continuous⟩

def realPart (f : ComplexBand) : FunctionOnBand :=
  ⟨fun z => (f z).re, continuous_re.comp f.continuous⟩

def imagPart (f : ComplexBand) : FunctionOnBand :=
  ⟨fun z => (f z).im, continuous_im.comp f.continuous⟩

theorem lift_cont : Continuous lift :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_ofReal.comp
    (show Continuous (fun p : FunctionOnBand × Band => p.1 p.2) by fun_prop))

namespace Sample
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : Sample X E)

theorem band_real (z : ↥(spectrum ℂ M.T)) : z.val.re ∈ unitInterval := by
  have hz : z.val.re ∈ spectrum ℝ M.T := by
    apply (spectrum.algebraMap_mem_iff ℂ).mp
    change (↑z.val.re : ℂ) ∈ _
    rw [← M.pos.isSelfAdjoint.mem_spectrum_eq_re z.property]
    exact z.property
  exact M.band ⟨_,hz⟩

def bandMap : C(↥(spectrum ℂ M.T),Band) :=
  ⟨fun z => ⟨z.val.re,M.band_real z⟩,
    (continuous_re.comp continuous_subtype_val).subtype_mk _⟩

def cc : ComplexBand →⋆ₐ[ℂ] (E →L[ℂ] E) :=
  (cfcHom (R := ℂ) M.pos.isSelfAdjoint.isStarNormal).comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ M.bandMap)

theorem cc_cont : Continuous M.cc :=
  (cfcHom_continuous (R := ℂ) M.pos.isSelfAdjoint.isStarNormal).comp
    (ContinuousMap.continuous_precomp M.bandMap)

theorem cc_bound (f : ComplexBand) : ‖M.cc f‖ ≤ ‖f‖ := by
  change ‖cfcHom (R := ℂ) M.pos.isSelfAdjoint.isStarNormal (f.comp M.bandMap)‖ ≤ ‖f‖
  rw [norm_cfcHom _ _ M.pos.isSelfAdjoint.isStarNormal]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z => f.norm_coe_le_norm (M.bandMap z)

theorem cc_coord : M.cc (lift coord) = M.T := by
  have k : (lift coord).comp M.bandMap = (ContinuousMap.id ℂ).restrict (spectrum ℂ M.T) := by
    ext z : 1
    exact (M.pos.isSelfAdjoint.mem_spectrum_eq_re z.property).symm
  change cfcHom (R := ℂ) M.pos.isSelfAdjoint.isStarNormal ((lift coord).comp M.bandMap) = _
  rw [k,cfcHom_id]

theorem cc_real (f : FunctionOnBand) : M.cc (lift f) = M.calculus f := by
  induction f using band_induction with
  | constant r =>
    have e : lift (.const _ r) = (r:ℂ) • (1 : ComplexBand) := by ext z : 1; simp [lift]
    ext x
    rw [e,map_smul,map_one,smul_apply,one_apply_eq_self,M.const_apply,Complex.coe_smul]
  | coordinate => rw [M.cc_coord,M.identity]
  | add f g hf hg =>
    rw [show lift (f+g) = lift f + lift g by ext z : 1; simp [lift],map_add,map_add,hf,hg]
  | mul f g hf hg =>
    rw [show lift (f*g) = lift f * lift g by ext z : 1; simp [lift],map_mul,map_mul,hf,hg]
  | closed => exact isClosed_eq (M.cc_cont.comp lift_cont) M.continuous

theorem cc_parts (f : ComplexBand) :
    M.cc f = M.calculus (realPart f) + I • M.calculus (imagPart f) := by
  rw [← M.cc_real,← M.cc_real,← map_smul,← map_add]
  congr 1
  ext z : 1
  change f z = ((f z).re : ℂ) + I * (f z).im
  rw [mul_comm,re_add_im]

end Sample

end
end Theory.EuclideanWord
