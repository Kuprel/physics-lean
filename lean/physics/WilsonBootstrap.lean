import math.WilsonBootstrap

/-!
# A four-dimensional purity bootstrap

For positive partition functions on even rectangular tori, assume
pressure decreases as any side grows and that directional purity
improves quadratically. A single pair of cubes with total deficit
at most 1/75 then gives exponential control on all larger cubes.

Lengths in this module count pairs of lattice slices. The constant
in the pressure definition differs by a factor 16 from pressure
per lattice site. Only ratios at fixed bare parameters occur.

The directional and simultaneous doubling method comes from the
periodic spin-one Haldane gap argument and Grover's generalization
(https://arxiv.org/abs/2611.07400). For a related scalar recursion
see https://rstation.ai/problems/yang_mills/papers/4. We control each
intermediate volume directly by the pressure of the initial box.
All four rational losses are verified below.
-/

set_option autoImplicit false

namespace Theory.WilsonBootstrap
open Real Filter Topology
noncomputable section

def exponent := Real.log (300/299)

theorem exponent_pos : 0 < exponent := Real.log_pos (by norm_num)

theorem Transfer.exponential {Z : Shape → ℝ} (t : Transfer Z) {n m : ℕ+}
    (h : defect Z (cube n) ≤ 1/75) (a : n ≤ m) (i : Fin 4) :
    axial Z i (cube m) ≤ Real.exp (-exponent * m.val / (2*n.val)) := by
  obtain ⟨j,u,v⟩ := t.cube_estimate h a
  apply ((t.axial_le i _).trans v).trans
  have g : (299/300:ℝ) = Real.exp (-exponent) := by
    rw [Real.exp_neg,exponent,Real.exp_log (by norm_num : (0:ℝ) < 300/299)]
    norm_num
  rw [g,← Real.exp_natCast_mul,Real.exp_le_exp,Nat.cast_pow,Nat.cast_ofNat]
  have p : (0:ℝ) < n.val := by exact_mod_cast n.pos
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*n.val)).mpr
  linarith only [mul_le_mul_of_nonneg_left u.le exponent_pos.le]

end
end Theory.WilsonBootstrap
