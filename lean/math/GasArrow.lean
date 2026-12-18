import math.GasLaw
import math.CountLimits

/-!
# Extensive growth of the occupied cell's log volume
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

open CountCells
open scoped Classical

abbrev Sample := ℕ → Phase
abbrev law : Measure Sample := iid initial
abbrev ambient : Measure Sample := iid liouville

def advance (t : ℝ) (x : Sample) : Sample := fun i => flow t (x i)

theorem microscopic_invariance (t : ℝ) : MeasurePreserving (advance t) ambient ambient := by
  refine ⟨measurable_pi_lambda _ (fun i => (measurable_flow t).comp (measurable_pi_apply i)), ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => liouville)
    (f := fun _ => flow t) (fun _ => measurable_flow t)).trans (by simp only [(invariant t).map_eq])

theorem allowed : ∀ᵐ x ∂law, ∀ i, (x i).2 ∈ shell := by
  rw [ae_all_iff]
  intro i
  have h : MeasurePreserving Prod.snd initial momentLaw :=
    ⟨measurable_snd, Measure.snd_prod⟩
  exact (h.comp (measurePreserving_eval_infinitePi (fun _ : ℕ => initial) i)).quasiMeasurePreserving.ae in_shell

def count (n : ℕ) (t : ℝ) (x : Sample) := tally n (hit t) x

theorem finite_sample {n : ℕ} (t : ℝ) {x y : Sample} (h : ∀ i < n, x i = y i) :
    count n t x = count n t y := by
  have e : hits n (hit t) x = hits n (hit t) y := Finset.filter_congr
    (fun i hi => by rw [h i (Finset.mem_range.mp hi)])
  exact congrArg Finset.card e

theorem transport (n : ℕ) (t : ℝ) (x : Sample) :
    count n 0 (advance t x) = count n t x := by
  unfold count tally hits
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  simp only [hit, mem_preimage, advance, flow_zero]

/-- The same N+1 cells at every time. -/
def partitionCell (n k : ℕ) : Set Sample := cell n k (hit 0)

theorem unique_cell (n : ℕ) (x : Sample) :
    ∃! k : Fin (n+1), x ∈ partitionCell n k := partition n (hit 0) x

theorem fixed_volume (n k : ℕ) : ambient.real (partitionCell n k) = mass n k :=
  cell_mass n k (measurable_hit 0) (volume_hit 0)

theorem positive_cell {n k : ℕ} (hk : k ≤ n) : 0 < ambient.real (partitionCell n k) :=
  (mass_pos hk).trans_eq (fixed_volume n k).symm

def occupiedVolume (n : ℕ) (t : ℝ) (x : Sample) : ℝ :=
  ambient.real (partitionCell n (count n 0 (advance t x)))

theorem volume_eq (n : ℕ) (t : ℝ) (x : Sample) :
    occupiedVolume n t x = mass n (tally n (hit t) x) := by
  rw [occupiedVolume, fixed_volume, transport]
  rfl

theorem volume_measurable (n : ℕ) (t : ℝ) : Measurable (occupiedVolume n t) := by
  simp_rw [funext (volume_eq n t)]
  exact (measurable_of_countable (mass n)).comp (tally_measurable n (measurable_hit t))

def gain : ℝ := log 2 - binEntropy bias

theorem gain_pos : 0 < gain := by
  rw [gain, sub_pos, binEntropy_lt_log_two]
  simpa only [one_div] using bias_gt.ne'
theorem growth_rate :
    ∀ᵐ x ∂law, Tendsto (fun n : ℕ =>
        (log (occupiedVolume n (1/2) x) - log (occupiedVolume n 0 x)) / n)
      atTop (𝓝 gain) := by
  have h₀ : initial.real (hit 0) = bias := by
    rw [Measure.real_def, initial_hit, ENNReal.toReal_ofReal
      ((show (0:ℝ) ≤ 1/2 by norm_num).trans bias_gt.le)]
  have h₁ : initial.real (hit (1/2)) = 2⁻¹ := by
    rw [Measure.real_def, mixed_hit, ENNReal.toReal_ofReal (by norm_num), one_div]
  filter_upwards [almost_sure_rate (μ := initial) (measurable_hit 0),
    almost_sure_rate (μ := initial) (measurable_hit (1/2))] with x h k
  rw [h₀] at h
  rw [h₁, binEntropy_two_inv] at k
  have r := k.sub h
  rw [show log 2 - log 2 - (binEntropy bias - log 2) = gain by unfold gain; ring] at r
  simp_rw [volume_eq, sub_div]
  exact r

theorem growth :
    Tendsto (fun n : ℕ => law.real {x | gain/2 * n ≤ log (occupiedVolume n (1/2) x) -
        log (occupiedVolume n 0 x)}) atTop (𝓝 1) := by
  apply probability_one
  · intro n
    exact measurableSet_le measurable_const
      ((volume_measurable n (1/2)).log.sub (volume_measurable n 0).log)
  filter_upwards [growth_rate] with x hx
  filter_upwards [eventually_gt_atTop (0:ℕ), hx.eventually
    (lt_mem_nhds (half_lt_self gain_pos))] with n hn h
  exact (lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp h |>.le

/-- A shared infinite product law supplies every finite sample prefix. -/
theorem arrow :
    ∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
      Tendsto (fun n => law.real {x | c * n ≤ log (occupiedVolume n (t n) x) -
        log (occupiedVolume n 0 x)}) atTop (𝓝 1) :=
  ⟨gain/2, half_pos gain_pos, fun _ => 1/2, fun _ => by norm_num, growth⟩


end
end Theory.TestGas
