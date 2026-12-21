import math.AbelLift

/-!
# Rectangular grids and repeated spatial rows

The two sums over pairs of points can be grouped by coordinate.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Finset LaplaceTests

theorem sum_pairs {α β : Type} (s : Finset α) (t : Finset β)
    (f : α × β → α × β → ℝ) :
    (∑ i ∈ s ×ˢ t, ∑ j ∈ s ×ˢ t, f i j) =
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ d ∈ t, f (a,c) (b,d) := by
  simp only [sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

def grid (a b c : ℝ) (i : ℕ × ℕ × ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![i.1*a, i.2.1*b, i.2.2*c]

theorem lag (i j : ℕ) (a : ℝ) :
    (j*a-i*a)^2 = (Nat.dist i j * a)^2 := by
  rcases le_total i j with h|h
  · rw [show Nat.dist i j = j-i by unfold Nat.dist; omega,Nat.cast_sub h,sub_mul]
  rw [show Nat.dist i j = i-j by unfold Nat.dist; omega,Nat.cast_sub h,sub_mul,sub_sq_comm]

theorem grid_distance (a b c : ℝ) (i j : ℕ × ℕ × ℕ) (t : ℝ) :
    Real.sqrt (t^2 + ‖grid a b c j - grid a b c i‖^2) =
      radius (radius (radius t (Nat.dist i.1 j.1 * a))
        (Nat.dist i.2.1 j.2.1 * b)) (Nat.dist i.2.2 j.2.2 * c) := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  simp only [PiLp.sub_apply,grid,Matrix.cons_val_zero,
    Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
  change Real.sqrt (t^2 + (((j.1:ℝ)*a-i.1*a)^2 + ((j.2.1:ℝ)*b-i.2.1*b)^2 +
    ((j.2.2:ℝ)*c-i.2.2*c)^2)) = Real.sqrt (_ + _)
  rw [lag,lag,lag,radius_sq,radius_sq,add_assoc,add_assoc,add_assoc]

def box (l k n : ℕ) := range l ×ˢ (range k ×ˢ range n)

theorem grid_eq (F : ℝ → ℝ) (l k n : ℕ) (a b c t : ℝ) :
    (∑ i ∈ box l k n, ∑ j ∈ box l k n,
      F (Real.sqrt (t^2 + ‖grid a b c j - grid a b c i‖^2))) =
        lift (lift (lift F n c) k b) l a t := by
  simp only [box,sum_pairs,grid_distance,lift,row]

end
end Theory.RadialTrace
