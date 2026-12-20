import math.EuclideanWordReconstruct

/-!
# The common compact spectral interval of all transfer operators
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace

abbrev Band := ↥unitInterval
abbrev FunctionOnBand := C(Band,ℝ)
abbrev coord : FunctionOnBand := (ContinuousMap.id ℝ).restrict unitInterval

@[elab_as_elim]
theorem band_induction {P : FunctionOnBand → Prop}
    (constant : ∀ r, P (.const _ r)) (coordinate : P coord)
    (add : ∀ f g, P f → P g → P (f+g)) (mul : ∀ f g, P f → P g → P (f*g))
    (closed : IsClosed {f | P f}) (f : FunctionOnBand) : P f :=
  ContinuousMap.induction_on_of_compact constant coordinate
    (by rw [star_trivial]; exact coordinate) add mul
    (fun _ h => closed.mem_of_frequently_of_tendsto h tendsto_id) f

namespace Sample
variable {X H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : Sample X H)

theorem band (r : ↥(spectrum ℝ M.T)) : r.val ∈ unitInterval := by
  have : Nontrivial H := ⟨M.Ω,0,by
    intro h
    have n := M.normalized
    rw [h,norm_zero] at n
    exact zero_ne_one n⟩
  exact ⟨SpectrumRestricts.nnreal_iff.mp M.pos.spectrumRestricts _ r.property,
    (le_abs_self _).trans ((spectrum.norm_le_norm_of_mem r.property).trans M.bound)⟩

def restrictBand : C(↥(spectrum ℝ M.T),Band) :=
  ⟨fun r => ⟨r.val,M.band r⟩,continuous_subtype_val.subtype_mk _⟩

def calculus : FunctionOnBand →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  (cfcHom (R := ℝ) M.pos.isSelfAdjoint).comp (ContinuousMap.compStarAlgHom' ℝ ℝ M.restrictBand)

theorem continuous : Continuous M.calculus :=
  (cfcHom_continuous (R := ℝ) M.pos.isSelfAdjoint).comp
    (ContinuousMap.continuous_precomp M.restrictBand)

theorem identity : M.calculus coord = M.T := cfcHom_id (R := ℝ) M.pos.isSelfAdjoint

theorem real_function (f : FunctionOnBand) : IsSelfAdjoint (M.calculus f) := by
  rw [IsSelfAdjoint,← map_star,star_trivial]

theorem nonexpansive (f : FunctionOnBand) : ‖M.calculus f‖ ≤ ‖f‖ := by
  change ‖cfcHom (R := ℝ) M.pos.isSelfAdjoint (f.comp M.restrictBand)‖ ≤ ‖f‖
  rw [norm_cfcHom _ _ M.pos.isSelfAdjoint]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    fun r => f.norm_coe_le_norm (M.restrictBand r)

theorem const_apply (r : ℝ) (x : H) :
    M.calculus (.const _ r) x = r • x := by
  have e : ContinuousMap.const Band r = r • (1 : FunctionOnBand) := by
    ext z
    simp
  rw [e,map_smul,map_one,smul_apply,one_apply_eq_self]

theorem eigen {v : H} {z : Band} (e : M.T v = (z:ℝ) • v) (f : FunctionOnBand) :
    M.calculus f v = f z • v := by
  induction f using band_induction with
  | constant r => exact M.const_apply r _
  | coordinate => rw [M.identity]; exact e
  | add f g hf hg => rw [map_add,add_apply,hf,hg,
      ContinuousMap.add_apply,add_smul]
  | mul f g hf hg =>
    rw [map_mul,mul_apply_eq_comp,hg,← Complex.coe_smul,map_smul,
      Complex.coe_smul,hf,ContinuousMap.mul_apply,mul_comm,mul_smul]
  | closed =>
    exact isClosed_eq (M.continuous.clm_apply continuous_const)
      (show Continuous (fun f : FunctionOnBand => f z • v) by fun_prop)

variable {M} {N : Sample X K} {U : H ≃ₗᵢ[ℂ] K}

theorem calculus_map (e : ∀ x, U (M.T x) = N.T (U x)) (f : FunctionOnBand) :
    ∀ x, U (M.calculus f x) = N.calculus f (U x) := by
  induction f using band_induction with
  | constant r =>
    intro x
    rw [M.const_apply,N.const_apply,← Complex.coe_smul,map_smul,Complex.coe_smul]
  | coordinate => rw [M.identity,N.identity]; exact e
  | add f g hf hg =>
    intro x
    rw [map_add,map_add,add_apply,add_apply,map_add,hf,hg]
  | mul f g hf hg =>
    intro x
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hf,hg]
  | closed =>
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_eq (U.continuous.comp (M.continuous.clm_apply continuous_const))
        (N.continuous.clm_apply continuous_const)

end Sample

end
end Theory.EuclideanWord
