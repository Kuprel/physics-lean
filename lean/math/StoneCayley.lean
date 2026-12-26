import Mathlib
import math.Irreducible

/-!
# Cayley transform of a self-adjoint Hamiltonian

Both maps (x,Hx) ↦ Hx ± ix are bijective onto the entire Hilbert
space. The norm estimate gives closed range. Surjectivity then follows
from the vanishing of the two deficiency spaces, using equality with
the adjoint graph. The quotient is a bounded unitary.
-/
namespace Theory.StoneCayley

open Complex
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : E →ₗ.[ℂ] E}

def shift (A : E →ₗ.[ℂ] E) (c : ℂ) : A.graph →L[ℂ] E where
  toFun p := p.val.2 + c • p.val.1
  map_add' := by intros; simp [add_add_add_comm]
  map_smul' := by
    intro r p
    change r • p.val.2 + c • r • p.val.1 = r • (p.val.2 + c • p.val.1)
    rw [smul_add, smul_comm c r]
  cont := by fun_prop

variable [CompleteSpace E] (hA : IsSelfAdjoint A)
include hA

theorem orthogonal (x y : E) (hp : (x, y) ∈ A.graph) : ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := by
  have he := LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at he
  exact sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp (he ▸ hp : (x,y) ∈ A.graph.adjoint) x y hp)

theorem norm_sq (c : ℂ) (hc : c = I ∨ c = -I) (p : A.graph) :
    ‖shift A c p‖ ^ 2 = ‖p.val.2‖ ^ 2 + ‖p.val.1‖ ^ 2 := by
  have h := orthogonal hA p.val.1 p.val.2 p.property
  change ‖p.val.2 + c • p.val.1‖ ^ 2 = _
  apply Complex.ofReal_injective
  have hi (x : E) : (↑(‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, ofReal_pow]; rfl
  rw [ofReal_add, hi, hi, hi]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
    inner_smul_left, inner_smul_right, h]
  rcases hc with rfl | rfl <;> simp only [map_neg, conj_I, neg_neg] <;>
    linear_combination -⟪p.val.1, p.val.1⟫_ℂ * I_sq

theorem lower (c : ℂ) (hc : c = I ∨ c = -I) :
    AntilipschitzWith 1 (shift A c) := by
  apply ContinuousLinearMap.antilipschitz_of_bound
  intro p
  rw [NNReal.coe_one, one_mul, ← Submodule.norm_coe p, Prod.norm_def]
  have h := norm_sq hA c hc p
  apply max_le <;> nlinarith [norm_nonneg (shift A c p), sq_nonneg ‖p.val.1‖, sq_nonneg ‖p.val.2‖]

theorem onto (c : ℂ) (hc : c = I ∨ c = -I) : Function.Surjective (shift A c) := by
  have : IsClosed (A.graph : Set (E × E)) := hA.isClosed
  have : CompleteSpace A.graph := IsClosed.completeSpace_coe
  let S := LinearMap.range (shift A c).toLinearMap
  have : IsClosed (S : Set E) :=
    (lower hA c hc).isClosed_range (shift A c).uniformContinuous
  have : CompleteSpace S := IsClosed.completeSpace_coe
  have hS : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he := LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at he
    have hp : (x, c • x) ∈ A.graph := by
      rw [he, Submodule.mem_adjoint_iff]
      intro a b hab
      have h := (Submodule.mem_orthogonal S x).mp hx _ ⟨⟨(a,b), hab⟩, rfl⟩
      change ⟪b + c • a, x⟫_ℂ = 0 at h
      have hconj : starRingEnd ℂ c = -c := by rcases hc with rfl | rfl <;> simp
      rw [inner_add_left, inner_smul_left, hconj, neg_mul, ← sub_eq_add_neg] at h
      exact (inner_smul_right a x c).symm ▸ h
    have hn : -c = I ∨ -c = -I := by rcases hc with rfl | rfl <;> simp
    have hzero : (⟨(x,c • x), hp⟩ : A.graph) = 0 := by
      apply (lower hA (-c) hn).injective
      rw [map_zero]
      change c • x + -c • x = 0
      rw [neg_smul, add_neg_cancel]
    exact congrArg (fun p : A.graph => p.val.1) hzero
  exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp hS)

def solve (hA : IsSelfAdjoint A) (c : ℂ) (hc : c = I ∨ c = -I) : A.graph ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (shift A c).toLinearMap ⟨(lower hA c hc).injective, onto hA c hc⟩

def cayley (hA : IsSelfAdjoint A) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := (solve hA I (.inl rfl)).symm.trans (solve hA (-I) (.inr rfl))
  norm_map' x := by
    obtain ⟨p, rfl⟩ := (solve hA I (.inl rfl)).surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change ‖shift A (-I) p‖ = ‖shift A I p‖
    nlinarith [norm_sq hA I (.inl rfl) p, norm_sq hA (-I) (.inr rfl) p,
      norm_nonneg (shift A I p), norm_nonneg (shift A (-I) p)]

def op (hA : IsSelfAdjoint A) : E →L[ℂ] E :=
  (cayley hA).toContinuousLinearEquiv.toContinuousLinearMap

theorem unitary_op : op hA ∈ unitary (E →L[ℂ] E) := by
  unfold op
  constructor <;> rw [LinearIsometryEquiv.star_eq_symm] <;> ext x
  · exact (cayley hA).symm_apply_apply x
  · exact (cayley hA).apply_symm_apply x

theorem apply (x : A.domain) : op hA (A x + I • x.val) = A x - I • x.val := by
  let p : A.graph := ⟨_, A.mem_graph x⟩
  change solve hA (-I) (.inr rfl) ((solve hA I (.inl rfl)).symm
    ((solve hA I (.inl rfl)) p)) = _
  rw [LinearEquiv.symm_apply_apply]
  change A x + (-I) • x.val = _
  rw [neg_smul, sub_eq_add_neg]

theorem parametrize (v : E) : ∃ x : A.domain, A x + I • x.val = v := by
  obtain ⟨p, hp⟩ := onto hA I (.inl rfl) v
  obtain ⟨x, hx, ha⟩ := A.mem_graph_iff.mp p.property
  exact ⟨x, by rw [hx, ha]; exact hp⟩

end
end Theory.StoneCayley
