import math.BernsteinTests
import math.WilsonInvariant

/-!
# Successive sign tests from negative derivatives

A sign at order n for the negative derivative gives the sign at
order n+1 for the original function. No bound at time zero is used.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

variable {f g : ℝ → ℝ} {k n i : ℕ} {b h c : ℝ}

def Sign (n : ℕ) (f : ℝ → ℝ) := ∀ b h : ℝ, 0 < b → 0 ≤ h →
  ∀ i, 0 ≤ dropAt (fun j => f (j*h+b)) n i

theorem start (z : ∀ t, 0 < t → 0 ≤ f t) : Sign 0 f :=
  fun _ _ p q _ => z _ (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) q) p)

theorem Sign.add (u : Sign n f) (v : Sign n g) : Sign n (fun t => f t + g t) := by
  intro a d p q j
  rw [drop_add (fun r => f (r*d+a)) (fun r => g (r*d+a))]
  exact add_nonneg (u a d p q j) (v a d p q j)

theorem scale_eq (f : ℕ → ℝ) (c : ℝ) (n i : ℕ) :
    dropAt (fun j => c*f j) n i = c*dropAt f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [drop_succ,ih,ih,drop_succ,mul_sub]

theorem Sign.scale (u : Sign n f) (p : 0 ≤ c) : Sign n (fun t => c*f t) := by
  intro a d v q j
  rw [scale_eq (fun r => f (r*d+a))]
  exact mul_nonneg p (u a d v q j)

theorem shift (f : ℝ → ℝ) (n i : ℕ) (h b : ℝ) :
    dropAt (fun j => f (j*h+b)) n (i+1) = dropAt (fun j => f (j*h+(b+h))) n i := by
  induction n generalizing i with
  | zero =>
    rw [drop_zero,drop_zero,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  | succ n ih =>
    rw [drop_succ,drop_succ (fun j => f (j*h+(b+h))),ih,ih (i+1)]

theorem differentiated (d : ∀ t, 0 < t → HasDerivAt f (-g t) t) (p : 0 < b)
    (q : 0 ≤ h) (n i : ℕ) :
    HasDerivAt (fun a => dropAt (fun j => f (j*h+a)) n i)
      (-dropAt (fun j => g (j*h+b)) n i) b := by
  induction n generalizing i with
  | zero =>
    simpa only [drop_zero,mul_one] using! (d _ (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg i) q) p)).comp b ((hasDerivAt_id' b).const_add (i*h))
  | succ n ih =>
    simpa only [drop_succ,neg_sub_neg,neg_sub] using (ih i).fun_sub (ih (i+1))

theorem Sign.step (u : Sign n g) (d : ∀ t, 0 < t → HasDerivAt f (-g t) t) :
    Sign (n+1) f := by
  intro a b p q j
  have z := WilsonInvariant.falling_from (a:=a)
    (d:=fun r => -dropAt (fun k => g (k*b+r)) n j)
    (fun _ e => differentiated d (p.trans_le e) q n j)
    (fun _ e => neg_nonpos.mpr (u _ _ (p.trans_le e) q j))
  rw [drop_succ,shift f]
  have w := le_add_of_nonneg_right (a:=a) q
  exact sub_nonneg.mpr (z (mem_Ici.mpr le_rfl) w w)

theorem all_signs (v : ∀ n, Sign n f) (c : ∀ t, 0 < t → ContinuousAt f t) :
    Positive f :=
  positive_of_drops (fun b p h q n i => v n b h p q i) c

end
end Theory.DampedRadial
