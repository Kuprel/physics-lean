import Mathlib
import math.Irreducible

/-!
# Mixed moments on a compact space of phases

Products allow repeated labels and independent conjugation of every
factor. Their complex linear span is dense as soon as the readings
separate points. The family of labels need not be countable.
-/
namespace Theory.PhaseMoments
noncomputable section
set_option autoImplicit false
open Set Submodule

variable {X ι : Type} [TopologicalSpace X] (v : ι → C(X,ℂ))

def letter (j : ι × Bool) := if j.2 then star (v j.1) else v j.1

def product (p : List (ι × Bool)) := (p.map (letter v)).prod

def polynomials := span ℂ (range (product v))

theorem product_mul (p q : List (ι × Bool)) :
    product v (p ++ q) = product v p * product v q := by simp [product]

theorem conjugate (p : List (ι × Bool)) :
    star (product v p) = product v (p.map fun j => (j.1,!j.2)) := by
  induction p with
  | nil => simp [product]
  | cons j p ih =>
    obtain ⟨i,b⟩ := j
    cases b <;> simp [product,letter,star_mul,mul_comm] at ih ⊢ <;> exact
      congrArg (fun z => _ * z) ih

theorem poly_mul {f g : C(X,ℂ)} (a : f ∈ polynomials v) (b : g ∈ polynomials v) :
    f*g ∈ polynomials v := by
  induction a using Submodule.span_induction with
  | zero => rw [zero_mul]; exact (polynomials v).zero_mem
  | add _ _ _ _ h k => rw [add_mul]; exact (polynomials v).add_mem h k
  | smul c _ _ h => rw [smul_mul_assoc]; exact (polynomials v).smul_mem c h
  | mem f e =>
    obtain ⟨p,rfl⟩ := e
    induction b using Submodule.span_induction with
    | zero => rw [mul_zero]; exact (polynomials v).zero_mem
    | add _ _ _ _ h k => rw [mul_add]; exact (polynomials v).add_mem h k
    | smul c _ _ h => rw [mul_smul_comm]; exact (polynomials v).smul_mem c h
    | mem g t =>
      obtain ⟨q,rfl⟩ := t
      exact subset_span ⟨_,product_mul v p q⟩

def algebra : StarSubalgebra ℂ C(X,ℂ) where
  carrier := (polynomials v : Set C(X,ℂ))
  algebraMap_mem' c := by
    have h : (1 : C(X,ℂ)) ∈ polynomials v := subset_span ⟨[],rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (polynomials v).smul_mem c h
  add_mem' := fun a b => (polynomials v).add_mem a b
  mul_mem' := fun a b => poly_mul v a b
  star_mem' := by
    intro f h
    change f ∈ polynomials v at h
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨p,rfl⟩ := h
      exact subset_span ⟨_,(conjugate v p).symm⟩
    | zero => rw [star_zero]; exact (polynomials v).zero_mem
    | add _ _ _ _ h k => rw [star_add]; exact (polynomials v).add_mem h k
    | smul c _ _ h => rw [star_smul]; exact (polynomials v).smul_mem _ h

theorem dense [CompactSpace X] (sep : ∀ x y : X, (∀ i, v i x = v i y) → x = y) :
    Dense (polynomials v : Set C(X,ℂ)) := by
  have a : (algebra v).SeparatesPoints := by
    intro x y e
    obtain ⟨i,t⟩ := not_forall.mp (mt (sep x y) e)
    have b : v i ∈ polynomials v := subset_span ⟨[(i,false)],by simp [product,letter]⟩
    exact ⟨_,⟨v i,b,rfl⟩,t⟩
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ a
  intro f
  change f ∈ (algebra v).topologicalClosure
  rw [h]
  exact trivial

end
end Theory.PhaseMoments
