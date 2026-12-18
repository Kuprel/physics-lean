import math.ErasureChain

/-!
# Uniform control of the heat and the ordered erasure limits
-/
namespace Theory.Quasistatic
open Matrix Thermal Shannon Composite Real Filter Topology Finset
open scoped Kronecker ComplexOrder
noncomputable section

variable {ρ : QubitState} {ε : ℝ} {n : ℕ}

theorem first_gap (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 0 < n) :
    0 ≤ gap (grid ε n 1) ∧ gap (grid ε n 1) ≤ 2 * mesh ε n / ε := by
  have d : 0 ≤ mesh ε n := div_nonneg (sub_nonneg.mpr he.2) (by positivity)
  have dn : mesh ε n ≤ n * mesh ε n :=
    le_mul_of_one_le_left d (by exact_mod_cast hn)
  have e := last ε hn
  unfold grid at e
  let q := grid ε n 1
  have eq : q = 1/2 - mesh ε n := by simp [q,grid]
  have l : ε ≤ q := by linarith
  have u : q ≤ 1 - q := by linarith
  have p := he.1.trans_le l
  have pe := he.1
  change 0 ≤ log (1-q) - log q ∧ log (1-q) - log q ≤ _
  refine ⟨sub_nonneg.mpr (log_le_log p u),?_⟩
  rw [← log_div (p.trans_le u).ne' p.ne']
  apply (log_le_sub_one_of_pos (div_pos (p.trans_le u) p)).trans
  have w : (1-q)/q - 1 = 2 * mesh ε n / q := by field_simp; linarith
  rw [w]
  exact div_le_div_of_nonneg_left (by positivity) pe l

theorem initial_bound (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) :
    |excited ρ - 1/2| ≤ 1/2 := by
  have h : 0 ≤ excited ρ := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 1))).1
  have l := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
  have p : (ρ 0 0).re = 1 - excited ρ := congrFun (probabilities hρ) 0
  rw [abs_le]
  constructor <;> linarith

theorem uniform_error (hp : ρ.PosSemidef) (hρ : ρ.trace = 1)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 0 < n) :
    |cost ρ ε n - (log 2 - binEntropy ε)| ≤
      ((1/2-ε) * (gap ε + 1/ε)) / n := by
  obtain ⟨h0,h1⟩ := finite_excess he hn
  obtain ⟨l,u⟩ := first_gap he hn
  rw [cost_eq hρ he hn,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg h0,abs_mul,abs_of_nonneg l]
  refine (add_le_add h1 (mul_le_mul (initial_bound hp hρ) u l (by norm_num))).trans ?_
  unfold mesh
  exact le_of_eq (by ring)

theorem quasistatic_cost (hp : ρ.PosSemidef) (hρ : ρ.trace = 1)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/2)) :
    Tendsto (cost ρ ε) atTop (𝓝 (log 2 - binEntropy ε)) := by
  have h : Tendsto (fun n : ℕ => ((1/2-ε) * (gap ε + 1/ε)) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs]
  exact uniform_error hp hρ he hn

theorem erasure_cost (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) :
    Tendsto (fun ε : ℝ => limUnder atTop (cost ρ ε)) (𝓝[>] 0) (𝓝 (log 2)) := by
  refine erasure.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with ε he u
  have h : ε ∈ Set.Ioc (0:ℝ) (1/2) := ⟨he,u.le⟩
  exact (quasistatic h).limUnder_eq.trans (quasistatic_cost hp hρ h).limUnder_eq.symm


end
end Theory.Quasistatic
