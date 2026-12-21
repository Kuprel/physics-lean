import math.StepSupport
import math.StepInterior

/-!
# Taking logarithms without losing the interior difference estimate

Subtract the affine function through the two middle sites from the
logarithm. The exponential of the new sequence is still reflection
positive. The middle values are one and the outer values are at
least one. Thus the logarithmic third difference is bounded by the
third difference of these exponentials.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open StepIntervals Real

structure Regular (L : ℕ) (f : ℕ → ℝ) : Prop where
  rising : Rising L f
  fourth : ∀ b c : ℝ, Fourth L (fun j => exp (f j + (b+c*j)))

variable {L n h : ℕ} {v f : ℕ → ℝ} {B : ℝ}

theorem Hankel.regular (k : Hankel L v) (d : ConvexSteps L v)
    (p : ∀ j, j ≤ L → 0 < v j) : Regular L (fun j => log (v j)) := by
  constructor
  · intro j b
    have x := p j (by omega)
    have y := p (j+1) (by omega)
    have z := p (j+2) b
    rw [← log_mul x.ne' z.ne',← Nat.cast_ofNat (R := ℝ) (n := 2),← log_pow]
    exact log_le_log (by positivity) (d j b)
  intro b c j s
  have e (i) (a : i ≤ L) : exp (log (v i) + (b+c*i)) = tilt v b c i := by
    rw [tilt,add_comm,exp_add,exp_log (p i a)]
  dsimp only
  rw [e _ s,e (j+3) (by omega),e (j+2) (by omega),e (j+1) (by omega),e j (by omega)]
  exact (k.tilted b c).fourth j s

theorem Regular.shift (d : Regular L f) (u w : ℝ) :
    Regular L (fun j => f j + (u+w*j)) := by
  constructor
  · intro i b
    push_cast
    linarith only [d.rising i b]
  intro b c
  have z : (fun j : ℕ => exp (f j + (u+w*j) + (b+c*j))) =
      fun j => exp (f j + (u+b+(w+c)*j)) := by
    funext j
    congr 1
    ring
  rw [z]
  exact d.fourth _ _

theorem exp_expand {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    |x-y| ≤ |exp x - exp y| := by
  have t {u w : ℝ} (p : 0 ≤ u) (s : u ≤ w) : w-u ≤ exp w - exp u := by
    have z := mul_le_mul_of_nonneg_left (add_one_le_exp (w-u)) (exp_pos u).le
    rw [← exp_add,show u+(w-u)=w by ring] at z
    linarith only [z,mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr p) (sub_nonneg.mpr s)]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (t b h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (exp x),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (t a h).trans (le_abs_self _)

def flat (f : ℕ → ℝ) (n j : ℕ) := f j - tangent f (n+1) j

theorem Regular.flat_fourth (d : Regular L f) (n : ℕ) :
    Fourth L (fun j => exp (flat f n j)) := by
  have e : (fun j => exp (flat f n j)) = fun j =>
      exp (f j + (-(f (n+1)) + ((n+1:ℕ):ℝ)*step 1 f (n+1) +
        -step 1 f (n+1)*j)) := by
    funext j
    unfold flat tangent
    congr 1
    ring
  rw [e]
  exact d.fourth _ _

theorem Regular.flat_third (d : Regular L f) (p : n+3 ≤ L) :
    |third 1 f n| ≤ |third 1 (fun j => exp (flat f n j)) n| := by
  have z : flat f n (n+1) = 0 := by simp [flat,tangent]
  have w : flat f n (n+2) = 0 := by
    unfold flat tangent step
    push_cast
    ring
  have e : third 1 f n = flat f n (n+3) - flat f n n := by
    rw [third_eq]
    unfold flat tangent step
    push_cast
    ring
  have k : ∀ i, i ≤ L → 0 ≤ flat f n i :=
    fun i t => sub_nonneg.mpr (d.rising.support (by omega) i t)
  rw [e,third_eq,mul_one,mul_one,z,w]
  exact (exp_expand (k _ p) (k n (by omega))).trans_eq (congrArg abs (by ring))

theorem Regular.interior (d : Regular L f) (p : 1 ≤ h)
    (x : 5*h ≤ n) (y : n+5*h ≤ L)
    (q : ∀ i, n ≤ i+5*h → i ≤ n+5*h → |f i| ≤ B) :
    (h:ℝ)^3 * |third 1 f n| ≤ 8*exp (4*B) := by
  refine (mul_le_mul_of_nonneg_left (d.flat_third (n:=n) (by omega))
    (by positivity : 0 ≤ (h:ℝ)^3)).trans ?_
  apply (d.flat_fourth n).interior p (by omega) (by omega)
  intro i a b
  rw [abs_of_pos (exp_pos _),exp_le_exp]
  exact (d.rising.local_bound (h := 3*h+1) (n := n+1) (by omega)
    (by omega) (by omega) (fun j e s => q j (by omega) (by omega)) i (by omega) (by omega)).2

end
end Theory.LoopBounds
