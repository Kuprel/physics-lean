import math.SlabConvexity

/-!
# Transferring the difference bound between reflection forms

A central mixed term is the difference of three diagonal terms.
The bounds survive polarization, with an absolute constant that is
independent of the order of the difference.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

def pairStep (f : ℕ → ℝ) (i : ℕ) := f i - 2*f (i+1) + f (i+2)

theorem take_two (f : ℕ → ℝ) (n i : ℕ) :
    diff (n+2) f i = diff n (pairStep f) i := by
  induction n generalizing i with
  | zero => simp only [diff,pairStep]; ring
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,diff,ih,ih]
    rfl

theorem triple {u v w f : ℕ → ℝ} (c : ∀ i, 2*f i = u i + v i - w i) (n i : ℕ) :
    2*diff n f i = diff n u i + diff n v i - diff n w i := by
  induction n generalizing i with
  | zero => exact c i
  | succ n ih =>
    simp only [diff]
    linarith only [ih i,ih (i+1)]

theorem transfer {u v w f : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (c : ∀ i, 2*f i = u i + v i - w i)
    (a : |diff n u 0| ≤ 2*B) (b : |diff n v 0| ≤ 2*B)
    (d : |diff n w 0| ≤ 8*B) : |diff n f 0| ≤ 6*B := by
  have e := triple c n 0
  have x := abs_le.mp a
  have y := abs_le.mp b
  have z := abs_le.mp d
  exact abs_le.mpr ⟨by linarith only [x,y,z,e],by linarith only [x,y,z,e]⟩

end
end Theory.SlabDifference
