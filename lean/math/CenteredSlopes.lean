import math.StepIntervals

/-!
# Moving the endpoints of a centered secant

Keep the midpoint between two neighboring sites. Controlling third
differences bounds the change in slope when an endpoint moves by
one lattice spacing. The bound is linear in the current radius.
-/
namespace Theory.StepIntervals
noncomputable section
set_option autoImplicit false

def secant (v : ℕ → ℝ) (n k : ℕ) := (v (n+k+1) - v (n-k)) / (2*(k:ℝ)+1)

def Bends (v : ℕ → ℝ) (n k : ℕ) (H : ℝ) : Prop :=
  k ≤ n ∧ 0 ≤ H ∧ ∀ i, n ≤ i+k → i+2 ≤ n+k → |third 1 v i| ≤ H

variable {n k m : ℕ} {v : ℕ → ℝ} {H : ℝ}

theorem Bends.less (u : Bends v n k H) (a : m ≤ k) : Bends v n m H :=
  ⟨a.trans u.1,u.2.1,fun i b c => u.2.2 i (by omega) (by omega)⟩

theorem Bends.pair (u : Bends v n k H) :
    |step 1 v (n+k) + step 1 v (n-k) - 2*step 1 v n| ≤ (k:ℝ)^2*H := by
  have b := u.1
  have a := square (v := step 1 v) (h := k) (n := n-k) (a := -H) (b := H)
    (fun i x y => abs_le.mp (u.2.2 i (by omega) (by omega)))
  unfold second at a
  have e : step k (step k (step 1 v)) (n-k) =
      step 1 v (n+k) + step 1 v (n-k) - 2*step 1 v n := by
    unfold step
    rw [Nat.sub_add_cancel b]
    ring
  rw [e,mul_neg] at a
  exact abs_le.mpr a

theorem secant_zero (v : ℕ → ℝ) (n : ℕ) : secant v n 0 = step 1 v n := by
  simp [secant,step]

theorem secant_add (s : k+1 ≤ n) (v : ℕ → ℝ) :
    (2*((k+1:ℕ):ℝ)+1) * secant v n (k+1) =
    (2*(k:ℝ)+1) * secant v n k + step 1 v (n+(k+1)) + step 1 v (n-(k+1)) := by
  unfold secant step
  rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity),
    show n-(k+1)+1=n-k by omega,show n+k+1=n+(k+1) by omega]
  ring

theorem Bends.central (u : Bends v n k H) :
    |secant v n k - step 1 v n| ≤ (k:ℝ)^2*H := by
  induction k with
  | zero => simp [secant_zero]
  | succ k ih =>
    have b := abs_le.mp (ih (u.less (Nat.le_succ k)))
    have a := abs_le.mp u.pair
    have e := secant_add u.1 v
    have c : 0 ≤ (2*(k:ℝ)+1) := by positivity
    have t : (k:ℝ)^2*H ≤ ((k+1:ℕ):ℝ)^2*H :=
      mul_le_mul_of_nonneg_right (by push_cast; gcongr; linarith) u.2.1
    have h := mul_le_mul_of_nonneg_left (neg_le_neg t |>.trans b.1) c
    have g := mul_le_mul_of_nonneg_left (b.2.trans t) c
    apply le_of_mul_le_mul_left _ (show 0 < 2*((k+1:ℕ):ℝ)+1 by positivity)
    rw [← abs_of_pos (show 0 < 2*((k+1:ℕ):ℝ)+1 by positivity),← abs_mul]
    rw [abs_of_pos (show 0 < 2*((k+1:ℕ):ℝ)+1 by positivity)]
    have r : 0 ≤ ((k+1:ℕ):ℝ)^2*H := mul_nonneg (sq_nonneg _) u.2.1
    push_cast at e h g a r ⊢
    exact abs_le.mpr ⟨by linarith only [a.1,e,h,r],by linarith only [a.2,e,g,r]⟩

theorem Bends.increment (u : Bends v n (k+1) H) :
    |secant v n (k+1) - secant v n k| ≤ 2*((k+1:ℕ):ℝ)*H := by
  have b := abs_le.mp (u.less (Nat.le_succ k)).central
  have a := abs_le.mp u.pair
  have e := secant_add u.1 v
  have r : 0 ≤ H := u.2.1
  have s : 0 ≤ (k:ℝ)*H := mul_nonneg (Nat.cast_nonneg _) r
  have t : 0 ≤ (k:ℝ)^2*H := mul_nonneg (sq_nonneg _) r
  have w : 0 < 2*((k+1:ℕ):ℝ)+1 := by positivity
  apply le_of_mul_le_mul_left _ w
  rw [← abs_of_pos w,← abs_mul,abs_of_pos w]
  push_cast at a e ⊢
  exact abs_le.mpr ⟨by linarith only [a.1,e,b.2,r,s,t],by linarith only [a.2,e,b.1,r,s,t]⟩

theorem Bends.move (u : Bends v n k H) (p : m ≤ k) :
    |secant v n k - secant v n m| ≤ ((k:ℝ)-m)*2*k*H := by
  induction k, p using Nat.le_induction with
  | base => simp
  | succ j a ih =>
    have b := ih (u.less (Nat.le_succ j))
    refine (abs_sub_le _ (secant v n j) _).trans ((add_le_add u.increment b).trans ?_)
    push_cast
    have r : 0 ≤ (j:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast a)
    linarith only [mul_nonneg r u.2.1]

end
end Theory.StepIntervals
