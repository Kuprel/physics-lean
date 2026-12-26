import math.BMNUnitaryMatch
import math.BMNModesIteration

/-!
# High-mode obstruction to differentiating the infinite dictionary
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Modes Filter Topology Real
variable {g : ℝ}

theorem turn_formula (g : ℝ) {m n : ℕ} (h : n < m) :
    turn g m n = mixing g m n - g^2*m^2*n^2/(bulkEnergy g m - bulkEnergy g n) := by
  rw [turn,traceRate,ite_eq_right h.ne',mixing,← neg_sub (bulkEnergy g m),div_neg_eq_neg_div]
  ring

theorem turn_rate (hg : 0 < g) (n : ℕ) :
    Tendsto (fun m : ℕ => turn g m n/m) atTop (𝓝 (-(g^2*(n:ℝ)^2)/(2*√g))) := by
  have a := (mixing_limit hg n).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have b : Tendsto (fun m : ℕ => bulkEnergy g n/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have c := ((frequency_slope hg.le).const_mul 2).sub b
  rw [sub_zero] at c
  have d := a.sub ((tendsto_const_nhds (x := g^2*(n:ℝ)^2)).div c (by positivity))
  rw [zero_sub,← neg_div] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop n] with m hm
  have p : 0 < m := by omega
  have k : bulkEnergy g m - bulkEnergy g n ≠ 0 :=
    sub_ne_zero.mpr (energy_strict hg hm).ne'
  simp only [turn_formula g hm,Pi.div_apply]
  rw [show 2*(frequency g m/m)-bulkEnergy g n/m =
    (bulkEnergy g m-bulkEnergy g n)/m by unfold bulkEnergy; ring]
  field_simp

theorem turn_diverges (hg : 0 < g) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun m => turn g m n) atTop atBot := by
  have h := (turn_rate hg n).neg_mul_atTop (by
    exact div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by positivity))
    tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_mul_cancel₀ _ (by positivity)

theorem zero_turn_limit (hg : 0 < g) :
    Tendsto (fun m => turn g m 0) atTop (𝓝 (tail g 0)) := by
  apply (mixing_limit hg 0).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp [turn_formula g hm]

/-- These are the off-diagonal equations alone. The diagonal
phases and the choice of a real or complex derivative are unrestricted. -/
def ColumnEquation (g : ℝ) (n : ℕ) (v : ℕ → ℂ) :=
  ∀ m, n < m → (transition g m n:ℂ) +
    ((bulkEnergy g m:ℂ) - bulkEnergy g n)*v m = traceRate g m n

theorem fixed_column (hg : 0 < g) {n : ℕ} {v : ℕ → ℂ} (h : ColumnEquation g n v)
    {m : ℕ} (hm : n < m) :
    v m = (turn g m n:ℂ) := by
  have k := sub_ne_zero.mpr (energy_strict hg hm).ne'
  rw [turn,Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr k),
    Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination h m hm

theorem no_column (hg : 0 < g) (n : ℕ) (v : ℕ → ℂ) (h : ColumnEquation g n v) :
    ¬ Summable (fun m => ‖v m‖^2) := by
  intro s
  have l : Tendsto (fun m => turn g m n ^ 2) atTop (𝓝 0) := by
    apply s.tendsto_atTop_zero.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [fixed_column hg h hm,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rcases n.eq_zero_or_pos with e|p
  · subst n
    exact (pow_ne_zero 2 (tail_pos hg 0).ne') (tendsto_nhds_unique
      ((zero_turn_limit hg).pow 2) l)
  obtain ⟨m,hm,k⟩ := ((l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
    ((turn_diverges hg p).eventually (eventually_lt_atBot (-1)))).exists
  change turn g m n^2 < 1 at hm
  change turn g m n < -1 at k
  nlinarith

end
end Theory.PlaneWave.Comparison
