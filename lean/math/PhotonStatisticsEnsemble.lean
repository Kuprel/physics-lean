import math.PhotonStatisticsPoisson

/-!
# A positive finite atomic moment fit yields normalized photon counts
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open Finset
variable {ι : Type*} [Fintype ι] {w a x : ι → ℝ}

def ensemble (x w : ι → ℝ) :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

theorem ensemble_read (p : ∀ i, 0 ≤ w i) (x : ι → ℝ) (n : ℕ) :
    counts (ensemble x w) n = ∑ i, w i * poisson (x i) n := by
  rw [counts,ensemble,integral_finsetSum_measure]
  · apply sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (p i),smul_eq_mul]
  intro i _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem ensemble_mixed (p : ∀ i, 0 ≤ w i) (q : ∀ i, 0 < x i) (u : ∑ i, w i = 1) :
    mixed (counts (ensemble x w)) := by
  refine ⟨_,?_,?_,rfl⟩
  · constructor
    rw [ensemble,Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,
      mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => p i),u,ENNReal.ofReal_one]
  rw [ensemble,ae_finsetSum_measure_iff]
  intro i _
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact (q i).le

theorem ensemble_sum (p : ∀ i, 0 ≤ w i) (x : ι → ℝ) (u : ∑ i, w i = 1) :
    HasSum (counts (ensemble x w)) 1 := by
  simp_rw [funext (ensemble_read p x)]
  rw [← u]
  apply hasSum_sum
  intro i _
  simpa only [mul_one] using (poisson_sum (x i)).mul_left (w i)

theorem realize_finite (p : ∀ i, 0 ≤ a i) (q : ∀ i, 0 < x i) (v : ∃ i, 0 < a i) :
    ∃ (P : ℕ → ℝ) (Z : ℝ), mixed P ∧ HasSum P 1 ∧ (∀ n, 0 < P n) ∧ 0 < Z ∧
      ∀ n, data P n = (∑ i, a i*x i^n)/Z := by
  let Z := ∑ i, a i * exp (x i)
  obtain ⟨j,b⟩ := v
  have k : 0 < Z := sum_pos' (fun i _ => mul_nonneg (p _) (exp_pos _).le)
    ⟨j,mem_univ _,mul_pos b (exp_pos _)⟩
  let w := fun i => a i * exp (x i)/Z
  have e (i) : 0 ≤ w i := div_nonneg (mul_nonneg (p i) (exp_pos _).le) k.le
  have r : ∑ i, w i = 1 := by unfold w; rw [← sum_div]; exact div_self k.ne'
  refine ⟨_,Z,ensemble_mixed e q r,ensemble_sum e _ r,fun n => ?_,k,fun n => ?_⟩
  · rw [ensemble_read e]
    refine sum_pos' (fun i _ => mul_nonneg (e i) (poisson_pos (q i).le _))
      ⟨j,mem_univ _,?_⟩
    have := q j
    unfold w poisson
    positivity
  rw [data,ensemble_read e,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [poisson,exp_neg]
  unfold w
  field_simp

end
end Theory.PhotonStatistics
