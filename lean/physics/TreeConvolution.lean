import math.TreeConvolution
import physics.BoundedInteraction

/-!
# Exponential weights in physical distance on the periodic square mesh

The bounds below have constants independent of both side length and
lattice spacing. They include the contribution of the diagonal.
-/
namespace Theory.TorusDecay
open Real QuarticLattice MassiveGreen Finset ScaledGreen
noncomputable section
variable {n : ℕ}

def B := 4096 + (1 + 4*GreenPowers.level 9^(2*9+1)) + 324

theorem bpos : 0 < B := by unfold B GreenPowers.level; positivity

variable {m : ℝ}
theorem bound (hm : 1 ≤ m) (i : Site n) :
    spacing n^2 * ∑ j, envelope m i j ≤ B := by
  have k := spacing_pos n
  have s : spacing n ≤ m * spacing n := le_mul_of_one_le_left k.le hm
  have h := weighted hm (small n) k.le s (lip i) i (self i)
  have p := UniformGreen.all_powers (zero_lt_one.trans_le hm) (UniformGreen.fits hm n) i 9
  have e (j : Site n) : W i j ^ 2 = weight (dist i) j := by
    rw [W,weight,sq,← exp_add]; congr 1; ring
  unfold envelope B
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
  have d := pow_le_pow_left₀ k.le s 2
  exact add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_right d (sum_nonneg (fun _ _ => sq_nonneg _))).trans h)
    ((mul_le_mul_of_nonneg_right d (sum_nonneg (fun _ _ => by positivity))).trans p)) (volume i)

end
end Theory.TorusDecay

/-!
# Weighted convolution bounds at a fixed coupling

The trial upper bound is the actual free Green function plus a decaying
remainder of unit amplitude. Its weighted cube is summable and square
summable. The tree estimate thus controls the cubic term without any
pointwise estimate on the divergent diagonal.
-/
namespace Theory.TreeConvolution
open Real QuarticLattice MassiveGreen TorusDecay Finset
noncomputable section

variable {n : ℕ} {m t : ℝ} {w : Site n → ℝ}

theorem mass (hm : 1 ≤ m) (hu : ∀ z, w z ≤ spacing n^2) (i : Site n) :
    ∑ z, w z * envelope m i z ≤ B := by
  refine le_trans ?_ (bound hm i)
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hu z)
    ((sq_nonneg _).trans (env hm i z).2.1)

theorem pair_sum (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (i j : Site n) (X Y : Site n → ℝ) {L : ℝ} (l : 0 ≤ L)
    (p : ∀ z, 0 ≤ X z) (b : ∀ z, X z+(X z)^2 ≤ L*envelope m i z)
    (q : ∀ z, Y z ≤ W j z * green m j z + 1) :
    ∑ z, w z * (X z*Y z) ≤ L*B+B := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (mass hm hu i) l) (mass hm hu j))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm L,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (pair_bound (p z) (q z) (b z) (env hm j z).2.1) (hw z)

variable {D : Site n → Site n → ℝ}

open LatticeGriffiths (two)
open LatticeSkeleton (deficit)

theorem cubic (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (p : ∀ i j, 0 ≤ D i j) (h : Trial m D) (i j : Site n) :
    W i j * ∑ z, w z * D i z ^ 3 * D z j ≤ 73*B := by
  let X (z : Site n) := W i z * D i z ^ 3
  let Y (z : Site n) := W z j * D z j
  have v (z) : 0 ≤ X z := mul_nonneg (exp_pos _).le (pow_nonneg (p _ _) _)
  have b (z) : X z + X z ^ 2 ≤ 72 * envelope m i z := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p i z) (h.upper i z) 3)
      (show 0 ≤ W i z from (exp_pos _).le)
    have q := (env hm i z).2.2
    have k : X z ≤ 8 * envelope m i z := a.trans q.1
    have l : X z^2 ≤ 64 * envelope m i z := (pow_le_pow_left₀ (v z) a 2).trans q.2
    linarith only [k,l]
  have a := pair_sum hm hw hu i j X Y (by norm_num : (0:ℝ) ≤ 72) v b
    (fun z => h.conv hm z j)
  refine le_trans ?_ (a.trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  refine (mul_le_mul_of_nonneg_right (triangle i z j)
    (mul_nonneg (mul_nonneg (hw z) (pow_nonneg (p _ _) _)) (p z j))).trans_eq ?_
  unfold X Y
  ring

theorem tree (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (h : Trial m (two m t w hw)) (i j : Site n) :
    W i j * |deficit m t w hw i i i j| ≤ 24*t*(73*B) := by
  have hp := zero_lt_one.trans_le hm
  obtain ⟨p,q⟩ := LatticeSkeleton.skeleton hp ht hw i i i j
  rw [abs_of_nonneg p]
  refine (mul_le_mul_of_nonneg_left q (show 0 ≤ W i j from (exp_pos _).le)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (cubic hm hw hu (LatticeGriffiths.positive hp ht hw) h i j)
  congr 1
  apply sum_congr rfl
  intro z _
  rw [exchange m t hw z i]
  ring

theorem linear (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (h : Trial m D) (i j : Site n) :
    ∑ z, w z * ((W i z * green m i z) * (W z j * D z j)) ≤ 3*B := by
  refine (pair_sum hm hw hu i j (fun z => W i z * green m i z)
    (fun z => W z j * D z j) (by norm_num : (0:ℝ) ≤ 2) ?_ ?_
      (fun z => h.conv hm z j)).trans_eq (by ring)
  · exact fun z => mul_nonneg (exp_pos _).le (nonneg (zero_lt_one.trans_le hm) i z)
  intro z
  linarith only [(env hm i z).1,(env hm i z).2.1]

theorem row (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (i : Site n) : ∑ z, w z * (W i z * green m i z) ≤ B :=
  le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (env hm i z).1 (hw z)) (mass hm hu i)

end
end Theory.TreeConvolution
