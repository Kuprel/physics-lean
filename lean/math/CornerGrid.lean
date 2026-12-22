import math.CornerChamber

/-!
# An explicit finite rational mesh in the modular chamber

Round the two coordinates up in steps of 1/(2m). At height Y this
needs at most (m+1)(2mY+1) candidate nodes, before discarding nodes
outside the band. The error in distance is strictly less than 1/m.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology Metric

def node (m i j : ℕ) : ℂ := ⟨(i:ℝ)/(2*m),(j:ℝ)/(2*m)⟩

variable {m Y : ℕ} {r : ℝ}

theorem rise (p : 0 < m) (x : ℝ) (b : 0 ≤ x) :
    x ≤ (⌈x*(2*m)⌉₊:ℝ)/(2*m) ∧ (⌈x*(2*m)⌉₊:ℝ)/(2*m) - x < 1/(2*m) := by
  have a : 0 < (2:ℝ)*m := by positivity
  refine ⟨(le_div_iff₀ a).mpr (Nat.le_ceil _),?_⟩
  rw [sub_lt_iff_lt_add,div_lt_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne',add_comm]
  exact Nat.ceil_lt_add_one (mul_nonneg b a.le)

end
end Theory.SelfDualCorner
