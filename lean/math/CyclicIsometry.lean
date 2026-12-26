import Mathlib
import math.Irreducible

/-!
# Isometries from matching matrix coefficients

Two families need not be linearly independent. Closing the span of their
pairs constructs the graph and extends the isometry in one step.
-/

namespace Theory.CyclicIsometry

open Submodule
noncomputable section

variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Total (a : I → H) := ∀ x : H, (∀ i, inner ℂ (a i) x = 0) → x = 0

theorem full [CompleteSpace H] {a : I → H} (h : Total a)
    {S : Submodule ℂ H} (c : IsClosed (S : Set H)) (hs : ∀ i, a i ∈ S) : S = ⊤ := by
  let : CompleteSpace S := c.completeSpace_coe
  let : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  apply Submodule.orthogonal_eq_bot_iff.mp
  exact eq_bot_iff.mpr fun x hx => h x fun i => (S.mem_orthogonal x).mp hx _ (hs i)

theorem extension [CompleteSpace H] [CompleteSpace K]
    (a : I → H) (b : I → K) (total : Total a)
    (gram : ∀ i j, inner ℂ (a i) (a j) = inner ℂ (b i) (b j)) :
    ∃ T : H →ₗᵢ[ℂ] K, ∀ i, T (a i) = b i := by
  let F := span ℂ (Set.range fun i => (a i, b i))
  let G := F.topologicalClosure
  have aux (x : H × K) (hx : x ∈ F) (y : H × K) (hy : y ∈ F) :
      inner ℂ x.1 y.1 = inner ℂ x.2 y.2 := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem y h => obtain ⟨j,rfl⟩ := h; exact gram i j
      | zero => simp
      | add _ _ _ _ p q => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, p, q]
      | smul _ _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, h]
    | zero => simp
    | add _ _ _ _ p q => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, p, q]
    | smul _ _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, h]
  have eq : (G : Set (H × K)) ⊆ {x | ‖x.1‖ = ‖x.2‖} := by
    apply closure_minimal _ (isClosed_eq continuous_fst.norm continuous_snd.norm)
    intro z hz
    change ‖z.1‖ = ‖z.2‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), aux z hz z hz, ← norm_eq_sqrt_re_inner]
  let : CompleteSpace G := F.isClosed_topologicalClosure.completeSpace_coe
  let P : G →ₗᵢ[ℂ] H := {
    toLinearMap := (LinearMap.fst ℂ H K).comp G.subtype
    norm_map' := fun x => by
      change ‖x.val.1‖ = ‖x.val‖
      rw [Prod.norm_def, ← show ‖x.val.1‖ = ‖x.val.2‖ from eq x.property, max_self] }
  let Q : G →ₗᵢ[ℂ] K := {
    toLinearMap := (LinearMap.snd ℂ H K).comp G.subtype
    norm_map' := fun x => by
      change ‖x.val.2‖ = ‖x.val‖
      rw [Prod.norm_def, show ‖x.val.1‖ = ‖x.val.2‖ from eq x.property, max_self] }
  have gen (i : I) : (a i, b i) ∈ G :=
    F.le_topologicalClosure (subset_span ⟨i,rfl⟩)
  have sur : Function.Surjective P := LinearMap.range_eq_top.mp
    (full total (S := LinearMap.range P.toLinearMap) P.isometry.isClosedEmbedding.isClosed_range
      (fun i => ⟨⟨_, gen i⟩, rfl⟩))
  let U := LinearIsometryEquiv.ofSurjective P sur
  refine ⟨Q.comp U.symm.toLinearIsometry, fun i => ?_⟩
  change Q (U.symm (a i)) = b i
  rw [show U.symm (a i) = ⟨_,gen i⟩ from U.symm_apply_eq.mpr rfl]
  rfl

theorem determine [CompleteSpace H] {a : I → H} (total : Total a)
    {A B : H →ₗᵢ[ℂ] K} (h : ∀ i, A (a i) = B (a i)) (x : H) : A x = B x := by
  have e := full total (S := LinearMap.eqLocus A.toLinearMap B.toLinearMap)
    (isClosed_eq A.continuous B.continuous) h
  exact show x ∈ LinearMap.eqLocus A.toLinearMap B.toLinearMap from e.symm ▸ mem_top

end
end Theory.CyclicIsometry
