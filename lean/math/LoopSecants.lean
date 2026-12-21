import math.LoopGrid

/-!
# Bounds between two pairs of sample points

Spatial and temporal log convexity bound every intermediate slope
between two measured secants. All coordinates are in physical units.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

def coord (d i : ℕ) := (i:ℝ)/d
def incline (f : ℕ → ℝ) (d i : ℕ) := (d:ℝ)*step 1 f i
def chord (f : ℕ → ℝ) (d i j : ℕ) := (f j-f i)/(coord d j-coord d i)

variable {d L a b c e i j : ℕ} {f : ℕ → ℝ} {B : ℝ}

theorem coord_less (p : 0 < d) : coord d i < coord d j ↔ i < j := by
  rw [coord,coord,div_lt_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_lt

theorem physical_support (s : Rising L f) (p : 0 < d) (n : i < L) (q : j ≤ L) :
    f i + (coord d j - coord d i)*incline f d i ≤ f j := by
  have t := s.support n j q
  unfold coord incline
  rw [← sub_div,← mul_assoc,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact t

theorem bounded_slope (s : Rising L f) (p : 0 < d)
    (l : a < b) (r : c < e) (m : e ≤ L)
    (x : -B ≤ chord f d a b) (y : chord f d c e ≤ B) (h : b ≤ i) (k : i ≤ c) :
    |incline f d i| ≤ B := by
  have lo : chord f d a b ≤ incline f d b := by
    rw [chord,div_le_iff₀ (sub_pos.mpr ((coord_less p).mpr l))]
    linarith only [physical_support s p (show b < L by omega) (show a ≤ L by omega)]
  have hi : incline f d c ≤ chord f d c e := by
    rw [chord,le_div_iff₀ (sub_pos.mpr ((coord_less p).mpr r))]
    linarith only [physical_support s p (show c < L by omega) m]
  exact abs_le.mpr ⟨(x.trans lo).trans
    (mul_le_mul_of_nonneg_left (s.increasing h (by omega)) (Nat.cast_nonneg d)),
    (mul_le_mul_of_nonneg_left (s.increasing k (by omega)) (Nat.cast_nonneg d)).trans
      (hi.trans y)⟩

theorem inside_lipschitz (s : Rising L f) (p : 0 < d)
    (l : a < b) (r : c < e) (m : e ≤ L)
    (x : -B ≤ chord f d a b) (y : chord f d c e ≤ B)
    (h : b ≤ i) (k : i ≤ c) (v : b ≤ j) (w : j ≤ c) :
    |f i-f j| ≤ |coord d i-coord d j| * B := by
  have z {u t : ℕ} (q : b ≤ u) (a₀ : u ≤ c) (t₀ : t ≤ c) :
      f u-f t ≤ |coord d t-coord d u| * B := by
    have g := physical_support s p (show u < L by omega) (show t ≤ L by omega)
    have o := mul_le_mul_of_nonneg_left (bounded_slope s p l r m x y q a₀)
      (abs_nonneg (coord d t-coord d u))
    rw [← abs_mul] at o
    linarith only [g,(abs_le.mp o).1]
  rw [abs_le]
  exact ⟨by linarith only [z v w k],(z h k w).trans_eq (by rw [abs_sub_comm])⟩

end
end Theory.LoopBounds
