import math.FieldMoments
import math.WickCluster

/-!
# Ordering insertions in a Gaussian vacuum

For a possibly complex two-point function B, a time-ordered contraction
always reads B in the order of the pulse labels. This produces a symmetric
kernel on pulse indices without imposing symmetry on B. Evaluating that
kernel on the original list is the same as first sorting the list and then
evaluating the ordinary vacuum correlations.
-/

namespace Theory.OrderedPairings
noncomputable section
open FreeField

variable {I T : Type*}

/-- Realize any ordered contraction algebraically. No positivity is needed. -/
theorem exchange (B : I → I → ℂ) (i j : I) (p l : List I) :
    wick B (p ++ i :: j :: l) - wick B (p ++ j :: i :: l) = (B i j - B j i) * wick B (p ++ l) := by
  let a (i : I) : Module.Dual ℂ (I →₀ ℂ) := Finsupp.linearCombination ℂ (B i)
  let v (i : I) : I →₀ ℂ := Finsupp.single i 1
  have e (i j : I) : a i (v j) = B i j := by simp [a,v,Finsupp.linearCombination_single]
  simpa only [FieldPolynomials.moment_wick,e] using FieldPolynomials.moment_exchange a v i j p l

theorem perm {B : I → I → ℂ} (sym : ∀ i j, B i j = B j i) {l r : List I} (e : l.Perm r)
    (p : List I) : wick B (p ++ l) = wick B (p ++ r) := by
  induction e generalizing p with
  | nil => rfl
  | cons i h ih => simpa using ih (p ++ [i])
  | swap i j l =>
    apply sub_eq_zero.mp
    rw [exchange,sym j i,sub_self,zero_mul]
  | trans _ _ x y => exact (x p).trans (y p)

private theorem drop (p : List I) (i : I) (l : List I) :
    (p ++ l).Sublist (p ++ i :: l) := by
  induction p with
  | nil => exact List.sublist_cons_self _ _
  | cons a p ih => exact ih.cons_cons a

private theorem restrict {B C : I → I → ℂ} {f : I} {W V : List I → ℂ}
    (p l : List I) (eq : ∀ i ∈ l, B f i = C f i)
    (h : ∀ s : List I, s.Sublist (p ++ l) → W s = V s) :
    contract B f W p l = contract C f V p l := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    rw [contract,contract,eq i (by simp),h _ (drop p i l)]
    congr 1
    apply ih (p ++ [i]) (fun j hj => eq j (by simp [hj]))
    simpa using h

theorem agree {B C : I → I → ℂ} {l : List I}
    (e : l.Pairwise (fun i j => B i j = C i j)) : wick B l = wick C l := by
  suffices ∀ n, ∀ r : List I, r.length ≤ n → r.Pairwise (fun i j => B i j = C i j) →
      wick B r = wick C r from this _ _ le_rfl e
  intro n
  induction n with
  | zero =>
    intro r hr _
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)]
    rfl
  | succ n ih =>
    rintro (_|⟨i,l⟩) hr h
    · rfl
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    rw [wick_cons,wick_cons]
    apply restrict _ _ a
    intro s hs
    rw [List.nil_append] at hs
    exact ih s (hs.length_le.trans (Nat.le_of_succ_le_succ hr)) (b.sublist hs)

variable [LinearOrder I]

def kernel (B : T → T → ℂ) (f : I → T) (i j : I) := B (f (min i j)) (f (max i j))

theorem symmetric (B : T → T → ℂ) (f : I → T) (i j : I) :
    kernel B f i j = kernel B f j i := by rw [kernel,kernel,min_comm,max_comm]

def arrange (f : I → T) (l : List I) := (l.insertionSort (· ≤ ·)).map f

theorem ordered (B : T → T → ℂ) (f : I → T) (l : List I) :
    wick B (arrange f l) = wick (kernel B f) l := by
  rw [arrange,wick_map]
  refine Eq.trans (agree ?_) (by
    simpa using perm (symmetric B f) (List.perm_insertionSort (· ≤ ·) l) [])
  exact (List.pairwise_insertionSort (· ≤ ·) l).imp fun {i j} h =>
    by simp [kernel,min_eq_left h,max_eq_right h]

end
end Theory.OrderedPairings
