import math.LoopWindow
import math.CenteredMixed

/-!
# Comparing the one-link force to a macroscopic four-corner reading

The entire estimate uses bounds on five surrounding log values and
separate reflection positivity. The aspect ratio r can grow. With
h comparable to d divided by the square root of r the error bound
is a constant times k/h.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open StepIntervals Real

def price (B : ℝ) (h : ℕ) := 8*exp (28*B)/(h:ℝ)^3

def reading (f : ℕ → ℕ → ℝ) (d x y r k : ℕ) := (d:ℝ)^2 * mixed f x y k (r*k)

variable {L x y r h k : ℕ} {B : ℝ} {v : ℕ → ℝ} {f : ℕ → ℕ → ℝ}

theorem Regular.bends (d : Regular L v) (a : Fits L x (6*h)) (p : 0 < h) (s : k ≤ h)
    (u : ∀ j, reach x (6*h) j → |v j| ≤ 7*B) : Bends v x k (price B h) := by
  obtain ⟨l,t⟩ := a
  refine ⟨by omega,by unfold price; positivity,?_⟩
  intro i z e
  have b := d.interior p (n:=i) (B:=7*B) (by omega) (by omega)
    (fun j w q => u j ⟨by omega,by omega⟩)
  unfold price
  rw [le_div_iff₀ (by positivity),mul_comm,show 28*B = 4*(7*B) by ring]
  exact b

theorem Surface.bends (d : Surface L f)
    (a : Fits L x (6*h)) (b : Fits L y (6*(r*h))) (p : 0 < h) (q : 0 < r) (s : k ≤ h)
    (c : Corners f x y (6*h) (6*(r*h)) B) :
    GridBend f x y k (r*k) (price B h) (price B (r*h)) := by
  have w := Nat.mul_le_mul_left r s
  have m := Nat.mul_pos q p
  constructor
  · intro j u v
    have z : reach y (6*(r*h)) j := ⟨by omega,by omega⟩
    exact (d.row j (z.2.trans b.right)).bends a p s fun _ t => d.window a b c t z
  intro i u v
  have z : reach x (6*h) i := ⟨by omega,by omega⟩
  exact (d.col i (z.2.trans a.right)).bends b m w fun _ t => d.window a b c z t

theorem Surface.comparison (d : Surface L f)
    (a : Fits L x (6*h)) (b : Fits L y (6*(r*h))) (p : 0 < h) (q : 0 < r) (s : k ≤ h)
    (c : Corners f x y (6*h) (6*(r*h)) B) (D : ℕ) :
    |reading f D x y r k - reading f D x y r 0| ≤
      48*exp (28*B) * ((D:ℝ)^2/(r*(h:ℝ)^2)) * (k/(h:ℝ)) := by
  have u := (d.bends a b p q s c).scales q
  unfold reading
  rw [Nat.mul_zero,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans_eq ?_
  unfold price
  push_cast
  field_simp
  ring

end
end Theory.LoopBounds
