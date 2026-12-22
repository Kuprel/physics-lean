import math.ChargeEquilibrium

/-!
# Exponential tilts of all five charges

Use finite partial sums so even an infinite basis requires no chosen
enumeration. The central potential is arbitrary. A finite partition
bound forces each bounded charge window to contain only finitely many
basis vectors.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real
open scoped Classical

abbrev Potential := Fin 5 → ℝ

def size (a : Potential) := ∑ i, |a i|

theorem size_nonneg (a : Potential) : 0 ≤ size a := Finset.sum_nonneg fun _ _ => abs_nonneg _

end
end Theory.ChargeGrowth
