import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# A positive contraction from measurements on a dense linear core

The construction first extends each row continuously, then uses
Riesz representation to obtain vectors. The columns form a bounded
linear map which extends to the Hilbert space.
-/
namespace Theory.DenseEffect
noncomputable section
set_option autoImplicit false
open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {j : V →ₗ[ℂ] H} {F : V → V → ℂ}

structure Valid (j : V →ₗ[ℂ] H) (F : V → V → ℂ) : Prop where
  dense : DenseRange j
  add : ∀ p q r, F p (q+r) = F p q + F p r
  scale : ∀ p c q, F p (c • q) = c * F p q
  hermitian : ∀ p q, conj (F p q) = F q p
  bound : ∀ p q, ‖F p q‖ ≤ ‖j p‖ * ‖j q‖
  nonneg : ∀ p, 0 ≤ (F p p).re

omit [CompleteSpace H] in
theorem ext_vector (hj : DenseRange j) {x y : H}
    (h : ∀ p, ⟪j p,x⟫_ℂ = ⟪j p,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  exact congrFun (hj.equalizer (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const) (funext h))

namespace Valid
variable (h : Valid j F)

def row (p : V) : V →ₗ[ℂ] ℂ where
  toFun := F p
  map_add' := h.add p
  map_smul' := h.scale p

def vector (p : V) : H := (toDual ℂ H).symm ((h.row p).extendOfNorm j)

theorem vector_left (p q : V) : ⟪h.vector p,j q⟫_ℂ = F p q := by
  rw [vector, toDual_symm_apply, LinearMap.extendOfNorm_eq h.dense ⟨_,h.bound p⟩]
  rfl

theorem vector_right (p q : V) : ⟪j p,h.vector q⟫_ℂ = F p q := by
  rw [← inner_conj_symm, vector_left, h.hermitian]

theorem vector_bound (p : V) : ‖h.vector p‖ ≤ ‖j p‖ := by
  rw [vector, LinearIsometryEquiv.norm_map]
  exact LinearMap.opNorm_extendOfNorm_le h.dense (norm_nonneg _) (h.bound p)

def column : V →ₗ[ℂ] H where
  toFun := h.vector
  map_add' p q := ext_vector h.dense fun r => by
    rw [inner_add_right, vector_right, vector_right, vector_right, h.add]
  map_smul' c p := ext_vector h.dense fun r => by
    rw [inner_smul_right, vector_right, vector_right, h.scale, RingHom.id_apply]

theorem column_bound (p : V) : ‖h.column p‖ ≤ 1 * ‖j p‖ := by
  rw [one_mul]
  exact h.vector_bound p

def effect : H →L[ℂ] H := h.column.extendOfNorm j

theorem apply (p : V) : h.effect (j p) = h.vector p :=
  LinearMap.extendOfNorm_eq h.dense ⟨1,h.column_bound⟩ p

theorem pairing (p q : V) : ⟪j p,h.effect (j q)⟫_ℂ = F p q := by
  rw [h.apply, h.vector_right]

theorem contraction : ‖h.effect‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le h.dense zero_le_one h.column_bound

theorem unique {T : H →L[ℂ] H} (ht : ∀ p q, ⟪j p,T (j q)⟫_ℂ = F p q) : h.effect = T := by
  refine ContinuousLinearMap.ext (congrFun (h.dense.equalizer h.effect.continuous T.continuous ?_))
  exact funext fun q => ext_vector h.dense fun p => (h.pairing p q).trans (ht p q).symm

theorem positive : h.effect.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  refine h.dense.induction_on x ?_ fun p => ?_
  · have a : Continuous (fun v => ⟪h.effect v,v⟫_ℂ) := h.effect.continuous.inner continuous_id
    have b : Continuous (fun v => RCLike.re ⟪h.effect v,v⟫_ℂ) := RCLike.continuous_re.comp a
    exact (isClosed_eq (Complex.continuous_ofReal.comp b) a).inter
      (isClosed_le continuous_const b)
  · rw [h.apply, vector_left, RCLike.re_to_complex]
    refine ⟨?_,h.nonneg p⟩
    have k := congrArg Complex.im (h.hermitian p p)
    rw [Complex.conj_im] at k
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

end Valid

variable {W K : Type*} [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] {k : W →ₗ[ℂ] K} {Q : W → W → ℂ}

theorem compare (a : Valid j F) (b : Valid k Q) (U : H ≃ₗᵢ[ℂ] K) (L : V →ₗ[ℂ] W)
    (h : ∀ p, U (j p) = k (L p)) (g : ∀ p q, F p q = Q (L p) (L q)) (x : H) :
    U (a.effect x) = b.effect (U x) := by
  have hm (q : V) : U (a.effect (j q)) = b.effect (U (j q)) := by
    apply U.symm.injective
    apply ext_vector a.dense
    intro p
    rw [U.symm_apply_apply, a.pairing, ← U.inner_map_map, U.apply_symm_apply,
      h p, h q, b.pairing, g]
  exact congrFun (a.dense.equalizer (U.continuous.comp a.effect.continuous)
    (b.effect.continuous.comp U.continuous) (funext hm)) x

end
end Theory.DenseEffect
