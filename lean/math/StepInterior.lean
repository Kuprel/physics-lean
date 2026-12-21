import math.StepIntervals
import math.LoopHankel

/-!
# An interior third-difference bound from fourth differences

The third difference is monotone. Its value at an interior point is
squeezed between two rescaled differences across a wide interval.
The gain is the cube of the width.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open StepIntervals

variable {L m n h : ℕ} {v : ℕ → ℝ} {B : ℝ}

theorem Fourth.increasing (c : Fourth L v) (a : m ≤ n) (b : n+3 ≤ L) :
    third 1 v m ≤ third 1 v n := by
  induction n, a using Nat.le_induction with
  | base => exact le_rfl
  | succ i s ih =>
    apply (ih (by omega)).trans
    have t := c i (by omega)
    rw [third_eq,third_eq]
    norm_num [Nat.add_assoc] at t ⊢
    linarith only [t]

theorem Fourth.average (c : Fourth L v) (u : n+3*h ≤ L) :
    (h:ℝ)^3 * third 1 v n ≤ third h v n ∧
      third h v n ≤ (h:ℝ)^3 * third 1 v (n+3*h-3) :=
  cube fun _ x y => ⟨c.increasing x (by omega),c.increasing (by omega) (by omega)⟩

theorem Fourth.interior (c : Fourth L v) (p : 1 ≤ h) (a : 3*h ≤ n) (b : n+3*h ≤ L)
    (q : ∀ i, n ≤ i+3*h → i ≤ n+3*h → |v i| ≤ B) :
    (h:ℝ)^3 * |third 1 v n| ≤ 8*B := by
  have k := (c.average (h:=h) b).1
  have k' := (c.average (h:=h) (n := n+3-3*h) (by omega)).2
  rw [show n+3-3*h+3*h-3=n by omega] at k'
  have t := third_bound (n := n) (h := h) (B := B) (v := v)
    (fun i u z => q i (by omega) z)
  have t' := third_bound (n := n+3-3*h) (h := h) (B := B) (v := v)
    (fun i u z => q i (by omega) (by omega))
  rw [← abs_of_nonneg (show 0 ≤ (h:ℝ)^3 by positivity),← abs_mul]
  exact abs_le.mpr ⟨(abs_le.mp t').1.trans k',k.trans (abs_le.mp t).2⟩

end
end Theory.LoopBounds
