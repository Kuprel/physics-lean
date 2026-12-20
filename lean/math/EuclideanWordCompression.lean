import math.EuclideanWordCompact

/-!
# Exact finite-dimensional compression of a prescribed list of separated records
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Submodule WightmanDomain
open scoped InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section
variable (S : Submodule ℂ E) [S.HasOrthogonalProjection]

def restrict (L : E →L[ℂ] E) : S →L[ℂ] S :=
  S.orthogonalProjectionOnto.comp (L.comp S.subtypeL)

theorem restrict_pos {L : E →L[ℂ] E} (h : L.IsPositive) : (restrict S L).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex] at h ⊢
  intro x
  change ↑(RCLike.re ⟪S.orthogonalProjectionOnto (L x.val),x⟫_ℂ) =
    ⟪S.orthogonalProjectionOnto (L x.val),x⟫_ℂ ∧ _
  simp only [restrict,ContinuousLinearMap.comp_apply,inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact h x.val

theorem restrict_bound (L : E →L[ℂ] E) : ‖restrict S L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact fun x => (S.norm_orthogonalProjectionOnto_apply_le (L x.val)).trans (L.le_opNorm x.val)

theorem restrict_sub (A B : E →L[ℂ] E) :
    ‖restrict S A - restrict S B‖ ≤ ‖A - B‖ := by
  rw [show restrict S A - restrict S B = restrict S (A-B) from
    ContinuousLinearMap.ext fun x => (map_sub S.orthogonalProjectionOnto _ _).symm]
  exact restrict_bound S _

theorem restrict_apply (L : E →L[ℂ] E) (x : S) (e : L x.val ∈ S) :
    (restrict S L x).val = L x.val := starProjection_eq_self_iff.mpr e

end

def length : List (Symbol X) → ℕ
  | [] => 0
  | none :: w => 1 + length w
  | some _ :: w => 3 + length w

namespace Sample
variable (M : Sample X E)

/-- Intermediate vectors between the three factors of a separated
insertion have to be retained as well. -/
def trace : List (Symbol X) → List E
  | [] => []
  | none :: w => M.state (none :: w) :: trace w
  | some i :: w => M.state (some i :: w) :: M.A i (M.T (M.state w)) ::
      M.T (M.state w) :: trace w

theorem count (w : List (Symbol X)) : (M.trace w).length = length w := by
  induction w with
  | nil => rfl
  | cons a w h => cases a <;> simp only [trace,List.length_cons,length,h] <;> omega

variable {S : Submodule ℂ E} [S.HasOrthogonalProjection] (v : M.Ω ∈ S)

def compression : Sample X S where
  T := restrict S M.T
  pos := restrict_pos S M.pos
  bound := (restrict_bound _ _).trans M.bound
  Ω := ⟨M.Ω,v⟩
  normalized := M.normalized
  fixed := by
    change S.orthogonalProjectionOnto (M.T M.Ω) = _
    rw [M.fixed]
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨M.Ω,v⟩
  A := fun i => restrict S (M.A i)
  positive := fun i => restrict_pos S (M.positive i)
  contraction := fun i => (restrict_bound _ _).trans (M.contraction i)

theorem traced (w : List (Symbol X)) (h : ∀ z ∈ M.trace w, z ∈ S) :
    ((M.compression v).state w).val = M.state w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none =>
      have k := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      change (restrict S M.T ((M.compression v).state w)).val = M.T (M.state w)
      rw [restrict_apply,k]
      rw [k]
      exact h _ (List.mem_cons_self (a := M.state (none :: w)))
    | some i =>
      simp only [trace,List.forall_mem_cons] at h
      have k := ih h.2.2.2
      change (restrict S M.T (restrict S (M.A i) (restrict S M.T
        ((M.compression v).state w)))).val = M.T (M.A i (M.T (M.state w)))
      have a : (restrict S M.T ((M.compression v).state w)).val = M.T (M.state w) := by
        rw [restrict_apply,k]
        rw [k]
        exact h.2.2.1
      have b : (restrict S (M.A i) (restrict S M.T ((M.compression v).state w))).val =
          M.A i (M.T (M.state w)) := by
        rw [restrict_apply,a]
        rw [a]
        exact h.2.1
      rw [restrict_apply,b]
      rw [b]
      exact h.1

theorem exact_entry (w : List (Symbol X)) (h : ∀ z ∈ M.trace w, z ∈ S) :
    (M.compression v).table w = M.table w := by
  change ⟪M.Ω,((M.compression v).state w).val⟫_ℂ = ⟪M.Ω,M.state w⟫_ℂ
  rw [M.traced v w h]

end Sample

end
end Theory.EuclideanWord
