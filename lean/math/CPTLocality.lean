import math.CPTSpin

/-! # Reversing a spacelike word one adjacent exchange at a time -/
namespace Theory.CPT
open Complex
noncomputable section

variable {A : Type*} (s : A → Spin)

def swap (a b : A) : ℂ := if (s a).even then 1 else (s b).grade

/-- At a spacelike configuration every adjacent pair in any permutation
obeys the graded exchange law. -/
def LocalOn (K : List A → ℂ) (w : List A) : Prop :=
  ∀ (l : List A) (a b : A) (r : List A), (l ++ a :: b :: r).Perm w →
    K (l ++ a :: b :: r) = swap s a b * K (l ++ b :: a :: r)

def cross (a : A) (w : List A) : ℂ := if (s a).even then 1 else grade s w

theorem move (K : List A → ℂ) (a : A) (w : List A) (h : LocalOn s K (a::w)) :
    K (a::w) = cross s a w * K (w++[a]) := by
  induction w generalizing K with
  | nil => simp [cross,grade]
  | cons b w ih =>
    have h' : LocalOn s (fun u => K (b::u)) (a::w) := by
      intro l c d r p
      exact h (b::l) c d r ((p.cons b).trans (List.Perm.swap a b w))
    have e : K (a::b::w) = swap s a b * K (b::a::w) :=
      h [] a b w (List.Perm.refl _)
    rw [e,ih (fun u => K (b::u)) h']
    unfold cross swap
    split <;> simp [grade,mul_assoc]

def reversal (w : List A) := twist s w * (if grade s w = 1 then 1 else -I)

theorem reversal_cons (a : A) (w : List A) :
    reversal s (a::w) = reversal s w * cross s a w := by
  have h : grade s w = 1 ∨ grade s w = -1 := by
    apply sq_eq_one_iff.mp
    rw [sq,grade_sq]
  have ge : grade s (a::w) = (s a).grade * grade s w := rfl
  have te : twist s (a::w) = (s a).factor * twist s w := rfl
  rw [reversal,reversal,ge,te,cross,Spin.grade,Spin.factor]
  rcases h with h|h <;> cases e : (s a).even <;>
    simp [h,show (-1:ℂ) ≠ 1 by norm_num] <;> ring_nf
  simp [I_sq]

theorem reverse_order (K : List A → ℂ) (w : List A) (h : LocalOn s K w) :
    K w = reversal s w * K w.reverse := by
  induction w generalizing K with
  | nil => simp [reversal,twist,grade]
  | cons a w ih =>
    have he : K (a::w) = reversal s w * K (a::w.reverse) :=
      ih (fun u => K (a::u)) (fun l b c r p => h (a::l) b c r (p.cons a))
    have hh : LocalOn s K (a::w.reverse) :=
      fun l b c r p => h l b c r (p.trans ((List.reverse_perm w).cons a))
    rw [he,move s K a _ hh,List.reverse_cons,reversal_cons,mul_assoc]
    simp [cross,grade]

theorem phase_reverse {K : List A → ℂ} {w : List A} (h : LocalOn s K w)
    (he : K w = grade s w * K w) :
    K w.reverse = twist s w * K w := by
  have h' : LocalOn s K w.reverse :=
    fun l b c r p => h l b c r (p.trans (List.reverse_perm w))
  rw [reverse_order s K w.reverse h',List.reverse_reverse]
  have e : reversal s w.reverse = reversal s w := by
    unfold reversal
    rw [show grade s w.reverse = grade s w from product_reverse _ _,
      show twist s w.reverse = twist s w from product_reverse _ _]
  rw [e,reversal]
  split
  · simp
  · have hk : K w = 0 := (mul_eq_zero.mp (show (grade s w-1)*K w = 0 by
      rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr ‹_›)
    simp [hk]

end
end Theory.CPT
