import math.BMNWrapTelescope
import physics.BMNWrapWeights

/-!
# Cancellation between successive virtual charges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory Real Finset

def shift := 324+864*BES.zetaSum 3-1440*BES.zetaSum 5

theorem charge_eq (m : ℕ) :
    contribution m = boundary m-boundary ((m:ℝ)+1) +
      864*BES.weight 3 m-1440*BES.weight 5 m := by
  rw [contribution,(single_charge (by simp : 1 ≤ (m:ℝ)+1)).value,telescope]
  unfold BES.weight
  ring

theorem finite_sum (n : ℕ) :
    ∑ m ∈ range n, contribution m = 324-boundary n +
      864*∑ m ∈ range n, BES.weight 3 m - 1440*∑ m ∈ range n, BES.weight 5 m := by
  simp only [charge_eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  have v := sum_range_sub (fun i : ℕ => boundary i) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,boundary_zero,sum_sub_distrib] at v
  linear_combination -v

theorem limit : Tendsto (fun n => ∑ m ∈ range n, contribution m) atTop (𝓝 shift) := by
  simp only [finite_sum]
  have p := ((boundary_limit.comp tendsto_natCast_atTop_atTop).const_sub 324).add
    ((BES.weights (p := 3) (by decide)).hasSum.tendsto_sum_nat.const_mul 864)
  rw [sub_zero] at p
  exact p.sub ((BES.weights (p := 5) (by decide)).hasSum.tendsto_sum_nat.const_mul 1440)

end
end Theory.PlaneWave.Wrapping
