import math.BMNCutoffSums

/-!
# Uniform control of the denominators near the selected free energy
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Modes Filter Topology Finset
variable {g e d : ℝ} {n : ℕ}

def Separated (g : ℝ) (n : ℕ) (d : ℝ) :=
  ∀ m, m ≠ n → 2*d ≤ |bulkEnergy g m - bulkEnergy g n|

theorem separation (hg : 0 < g) (n : ℕ) : ∃ d > 0, Separated g n d := by
  have next := energy_strict hg (Nat.lt_succ_self n)
  cases n with
  | zero =>
    refine ⟨(bulkEnergy g 1-bulkEnergy g 0)/2,by linarith,?_⟩
    intro m hm
    have p := (energy_strict hg).monotone (show 1 ≤ m by omega)
    linarith [le_abs_self (bulkEnergy g m - bulkEnergy g 0)]
  | succ k =>
    have prev := energy_strict hg (Nat.lt_succ_self k)
    let a := bulkEnergy g (k+1)-bulkEnergy g k
    let b := bulkEnergy g (k+2)-bulkEnergy g (k+1)
    refine ⟨min a b/2,half_pos (lt_min (sub_pos.mpr prev) (sub_pos.mpr next)),?_⟩
    intro m hm
    rcases lt_or_gt_of_ne hm with h|h
    · have p := (energy_strict hg).monotone (show m ≤ k by omega)
      have q : min a b ≤ bulkEnergy g (k+1) - bulkEnergy g k := min_le_left _ _
      linarith [neg_le_abs (bulkEnergy g m - bulkEnergy g (k+1))]
    · have p := (energy_strict hg).monotone (show k+2 ≤ m by omega)
      have q : min a b ≤ bulkEnergy g (k+2) - bulkEnergy g (k+1) := min_le_right _ _
      linarith [le_abs_self (bulkEnergy g m - bulkEnergy g (k+1))]

theorem denominator (s : Separated g n d) (r : |e-bulkEnergy g n| < d)
    (m : ℕ) (h : m ≠ n) : d ≤ |bulkEnergy g m-e| := by
  have t := abs_add_le (bulkEnergy g m-e) (e-bulkEnergy g n)
  rw [sub_add_sub_cancel] at t
  linarith [s m h]

theorem regular_near (hg : 0 < g) (n : ℕ) :
    ∀ᶠ e in 𝓝 (bulkEnergy g n), Regular g n e := by
  obtain ⟨d,hd,s⟩ := separation hg n
  filter_upwards [Metric.ball_mem_nhds (bulkEnergy g n) hd] with e he
  rw [Metric.mem_ball,Real.dist_eq] at he
  intro m h
  exact abs_pos.mp (hd.trans_le (denominator s he m h))

theorem total_continuous (M : ℕ) (reg : Regular g n e) (f k : ℕ → ℝ) :
    ContinuousAt (fun x => total M g n x f k) e := by
  unfold ContinuousAt total
  refine tendsto_finsetSum _ ?_
  intro m _
  by_cases a : m = n
  · simp only [term,ite_eq_left a]
    exact tendsto_const_nhds
  simp only [term,ite_eq_right a]
  exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (reg _ a)).tendsto

theorem term_bound (hd : 0 < d) (s : Separated g n d)
    (r : |e-bulkEnergy g n| < d) (f k : ℕ → ℝ) (m : ℕ) :
    |term g n e f k m - term g n (bulkEnergy g n) f k m| ≤
      |e-bulkEnergy g n|/d * |term g n (bulkEnergy g n) f k m| := by
  by_cases a : m = n
  · simp [term,a]
  have b := denominator s r m a
  have c := abs_pos.mp (hd.trans_le b)
  have u := abs_pos.mp ((show 0 < 2*d by positivity).trans_le (s m a))
  have p : term g n e f k m - term g n (bulkEnergy g n) f k m =
      (e-bulkEnergy g n)/(bulkEnergy g m-e) * term g n (bulkEnergy g n) f k m := by
    simp only [term,ite_eq_right a]
    field_simp
    ring
  rw [p,abs_mul,abs_div]
  gcongr

def absolute (M : ℕ) (g : ℝ) (n : ℕ) (f k : ℕ → ℝ) :=
  ∑ m ∈ range (M+1), |term g n (bulkEnergy g n) f k m|

theorem sum_bound (hd : 0 < d) (s : Separated g n d)
    (r : |e-bulkEnergy g n| < d) (M : ℕ) (f k : ℕ → ℝ) :
    |total M g n e f k - total M g n (bulkEnergy g n) f k| ≤
      |e-bulkEnergy g n|/d * absolute M g n f k := by
  rw [total,total,← sum_sub_distrib,absolute,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => term_bound hd s r f k m)

end
end Theory.PlaneWave.Cutoff
