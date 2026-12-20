import math.ChiralTraceLimit
import math.OccupationShift

/-!
# Uniform convergence on interior compact sets

Use the elementary bound |c_k| ≤ k+1 for the normalized evaluation
coefficient at unit flux normalization. It gives a summable majorant
on every closed subdisk of radius less than one.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open BosonLevels Filter Topology Set Metric

def contribution (j : ℕ) (z : ℂ) := component 1 z j • basis (oneIndex j)
def sumModes (m : ℕ) (z : ℂ) := ∑ j ∈ Finset.range m, contribution j z
def series (z : ℂ) := ∑' j, contribution j z

theorem sumModes_cont (m : ℕ) : Continuous (sumModes m) := by
  unfold sumModes contribution component
  fun_prop

theorem small_scale (j : ℕ) : ‖(scale 1 (j+2):ℂ)‖ ≤ (j:ℝ) + 3 := by
  rw [Complex.norm_real,Real.norm_eq_abs,scale,abs_of_nonneg (by positivity)]
  push_cast
  have h : 1 ≤ Real.sqrt ((j:ℝ)+2) := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem uniform_series {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    TendstoUniformlyOn sumModes series atTop (closedBall 0 r) := by
  have d : ‖r‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hr]
  have s : Summable (fun j : ℕ => ((j:ℝ)+3)*r^j) := by
    simpa only [add_mul] using (hasSum_coe_mul_geometric_of_norm_lt_one d).summable.add
      ((hasSum_geometric_of_norm_lt_one d).summable.mul_left 3)
  apply tendstoUniformlyOn_tsum_nat s
  intro j z hz
  rw [mem_closedBall,dist_zero_right] at hz
  rw [contribution,norm_smul,BosonLevels.orthonormal.1,mul_one,component,norm_mul,norm_pow]
  refine mul_le_mul (small_scale j) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_of_le_one (norm_nonneg z) (hz.trans h.le)
    (Nat.le_add_right j 2)).trans (pow_le_pow_left₀ (norm_nonneg z) hz j)

theorem continuous_series : ContinuousOn series (ball 0 1) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  obtain ⟨r,hr,h⟩ := exists_between hz
  exact ((uniform_series ((norm_nonneg z).trans hr.le) h).continuousOn
    (Frequently.of_forall fun n => (sumModes_cont n).continuousOn)).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds (by rwa [mem_ball,dist_zero_right])) ball_subset_closedBall) |>.continuousWithinAt

theorem at_point {p : Point} (hp : Inside p) : series (disk p) = packet 1 hp := by
  have a := (OccupationShift.Shift.expansion (coefficients 1 (inside_disk hp))).mapL
    (OccupationEmbedding.embed oneIndex).toContinuousLinearMap
  apply HasSum.tsum_eq
  apply a.congr_fun
  intro j
  change _ = OccupationEmbedding.embed oneIndex (_ • basis j)
  rw [map_smul,OccupationEmbedding.on_basis]
  rfl

end
end Theory.KaluzaKlein
