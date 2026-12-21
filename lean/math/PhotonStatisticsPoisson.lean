import math.SymmetricMomentsReadings

/-!
# From a mixture of Poisson laws to ordinary positive moments

For a nonnegative random intensity, n! times the probability of
count n is the nth moment of the law weighted by exp(-intensity).
All these moments are finite without moment assumptions on the input.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {ν : Measure ℝ} {P : ℕ → ℝ} {n m a b : ℕ}

def poisson (x : ℝ) (n : ℕ) := exp (-x) * (x^n/n.factorial)

def counts (ν : Measure ℝ) (n : ℕ) := ∫ x, poisson x n ∂ν

def data (P : ℕ → ℝ) (n : ℕ) := (n.factorial:ℝ)*P n

def mixed (P : ℕ → ℝ) :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧ P = counts ν

def tilted (ν : Measure ℝ) := ν.withDensity (fun x => ENNReal.ofReal (exp (-x)))

theorem poisson_sum (x : ℝ) : HasSum (poisson x) 1 := by
  have e : HasSum (fun n : ℕ => x^n / n.factorial) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h := e.mul_left (exp (-x))
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  exact h

theorem poisson_pos {x : ℝ} (p : 0 ≤ x) (n : ℕ) : 0 ≤ poisson x n := by
  unfold poisson
  positivity

theorem finite [IsProbabilityMeasure ν] (p : ∀ᵐ x ∂ν, 0 ≤ x) (n : ℕ) :
    Integrable (fun x => poisson x n) ν := by
  refine (integrable_const (1:ℝ)).mono' (by unfold poisson; fun_prop) ?_
  filter_upwards [p] with x u
  rw [Real.norm_of_nonneg (poisson_pos u _)]
  exact le_hasSum (poisson_sum x) n fun i _ => poisson_pos u i

theorem density_meas : Measurable (fun x : ℝ => ENNReal.ofReal (exp (-x))) := by fun_prop

theorem density_eq (x : ℝ) (n : ℕ) :
    (ENNReal.ofReal (exp (-x))).toReal • x^n = (n.factorial:ℝ) * poisson x n := by
  rw [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,poisson]
  field_simp

theorem moment_value [IsProbabilityMeasure ν] (n : ℕ) :
    moment (tilted ν) n = data (counts ν) n := by
  rw [moment,tilted,integral_withDensity_eq_integral_toReal_smul density_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),data,counts,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => density_eq x n)

theorem all_moments [IsProbabilityMeasure ν] (p : ∀ᵐ x ∂ν, 0 ≤ x) (n : ℕ) :
    Integrable (fun x => x^n) (tilted ν) := by
  rw [tilted,integrable_withDensity_iff_integrable_smul' density_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact ((finite p n).const_mul (n.factorial:ℝ)).congr
    (ae_of_all _ fun x => (density_eq x n).symm)

theorem lift (h : mixed P) (u : ∀ n, 0 < P n) :
    ∃ μ, Law μ ∧ ∀ n, moment μ n = data P n := by
  obtain ⟨ν,d,p,rfl⟩ := h
  refine ⟨tilted ν,⟨?_,all_moments p,?_⟩,moment_value⟩
  · exact (ae_withDensity_iff density_meas).mpr (p.mono fun _ h _ => h)
  intro n
  rw [moment_value,data]
  exact mul_pos (by positivity) (u n)

end
end Theory.PhotonStatistics
