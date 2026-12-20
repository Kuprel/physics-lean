import math.BMNModesGrowth
import math.BMNModesInterval

/-!
# Second-order contribution from repeated pair scattering
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Matrix Filter Topology Finset

def path (g : ℝ) (n m : ℕ) := transition g m n * mixing g m n

def iteration (g : ℝ) (n M : ℕ) := ∑ m ∈ range (M+1), path g n m

theorem iteration_eq {g : ℝ} (hg : 0 ≤ g) {M : ℕ} (n : Gap M) :
    remainder g n n = iteration g n.val M := by
  unfold remainder iteration
  simp only [Pi.sub_apply,Pi.smul_apply,column,mixing_diag,smul_eq_mul,mul_zero,sub_zero]
  rw [← Fin.sum_univ_eq_sum_range,mulVec,dotProduct]
  apply sum_congr rfl
  intro m _
  rw [entry_eq,transition_symm hg]
  rfl

theorem path_eq (g : ℝ) (m n : ℕ) :
    path g n m = (bulkEnergy g n - bulkEnergy g m) * mixing g m n^2 := by
  unfold path mixing
  by_cases h : bulkEnergy g n - bulkEnergy g m = 0
  · simp [h]
  field_simp

theorem frequency_slope {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun m : ℕ => frequency g m / m) atTop (𝓝 (√g)) := by
  have t : Tendsto (fun m : ℕ => 1/(m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <|
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have s := (t.add_const g).sqrt
  rw [zero_add] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [show (1:ℝ)/m^2 + g = (1+g*m^2)/m^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq (Nat.cast_nonneg _)]
  rfl

theorem path_limit {g : ℝ} (hg : 0 < g) (n : ℕ) :
    Tendsto (fun m : ℕ => path g n m / m) atTop (𝓝 (-2 * √g * tail g n^2)) := by
  have a : Tendsto (fun m : ℕ => bulkEnergy g n / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have r := (a.sub ((frequency_slope hg.le).const_mul 2)).mul ((mixing_limit hg n).pow 2)
  rw [zero_sub,← neg_mul] at r
  apply r.congr'
  exact Eventually.of_forall fun m => by simp only [path_eq,bulkEnergy]; ring

theorem accumulated {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N, f m)/(N:ℝ)^2) atTop (𝓝 (a/2)) := by
  have t : Tendsto (fun m : ℕ => f 0 / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have r := (weighted_limit (h.sub t)).add t
  rw [sub_zero,add_zero] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have p (i : ℕ) : (i:ℝ)*(f i/i - f 0/i) = f i - f 0 := by
    by_cases e : i = 0
    · simp [e]
    field_simp
  simp only [p,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

def divergence (g : ℝ) (n : ℕ) := √g * tail g n^2

theorem divergence_pos {g : ℝ} (hg : 0 < g) (n : ℕ) :
    0 < divergence g n := mul_pos (sqrt_pos.mpr hg) (pow_pos (tail_pos hg n) 2)

theorem iteration_rate {g : ℝ} (hg : 0 < g) (n : ℕ) :
    Tendsto (fun M : ℕ => iteration g n M / ((M:ℝ)+1)^2)
      atTop (𝓝 (-divergence g n)) := by
  have r := (accumulated (path_limit hg n)).comp (tendsto_add_atTop_nat 1)
  rw [show -2 * √g * tail g n^2 / 2 = -divergence g n by unfold divergence; ring] at r
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,iteration] using r

theorem iteration_diverges {g : ℝ} (hg : 0 < g) (n : ℕ) :
    Tendsto (iteration g n) atTop atBot := by
  have h : Tendsto (fun M : ℕ => ((M:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply ((iteration_rate hg n).neg_mul_atTop (neg_neg_of_pos (divergence_pos hg n)) h).congr'
  exact Eventually.of_forall fun _ => div_mul_cancel₀ _ (by positivity)

theorem cancellation {g : ℝ} (hg : 0 < g) (n : ℕ) {other : ℕ → ℝ} {b : ℝ}
    (h : Tendsto (fun M => iteration g n M + other M) atTop (𝓝 b)) :
    Tendsto (fun M : ℕ => other M / ((M:ℝ)+1)^2) atTop (𝓝 (divergence g n)) := by
  have t : Tendsto (fun M : ℕ => ((M:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have r := (h.div_atTop t).sub (iteration_rate hg n)
  rw [zero_sub,neg_neg] at r
  apply r.congr'
  exact Eventually.of_forall fun _ => by simp only [← sub_div,add_sub_cancel_left]

end
end Theory.PlaneWave.Modes
