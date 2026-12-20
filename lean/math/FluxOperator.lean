import math.FluxTransition

/-!
# Stability of matrix elements under a change of symbol

The normalized product of two wavefunctions is bounded by the mean
of their two normalized densities. Thus a uniform error in a bulk
observable controls every charge transition, independently of rank.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric PlaneGaussian Husimi Complex
open scoped ComplexConjugate

def density (N m : ℕ) (z : ℂ) := weightAt m z / mass N m

def pair (N m n : ℕ) (z : ℂ) :=
  mixed m n z / (Real.sqrt (mass N m * mass N n) : ℂ)

def closed (N : ℕ) := closedBall (0:ℂ) (cutoff N)

variable {N : ℕ} {A B : ℂ → ℂ} {ε : ℝ}

theorem density_int (N m : ℕ) : Integrable (density N m) :=
  (weightAt_integrable m).div_const _

theorem density_total (hn : 0 < N) (m : ℕ) : (∫ z in domain N, density N m z) = 1 := by
  unfold density
  rw [integral_div,← mass,div_self (mass_pos hn _).ne']

theorem pair_sq (hn : 0 < N) (m n : ℕ) (z : ℂ) :
    ‖pair N m n z‖^2 = density N m z * density N n z := by
  have h := mass_pos hn m
  have k := mass_pos hn n
  rw [pair,norm_div,div_pow,norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),
    mixed,norm_mul,norm_mul,norm_pow,norm_pow,norm_conj,norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < gaussian z from Real.exp_pos _),density,density,weightAt,weightAt,div_mul_div_comm]
  rw [Nat.mul_comm 2 m,Nat.mul_comm 2 n,pow_mul,pow_mul]
  ring

theorem pair_bound (hn : 0 < N) (m n : ℕ) (z : ℂ) :
    ‖pair N m n z‖ ≤ (density N m z + density N n z)/2 := by
  have b (j : ℕ) : 0 ≤ density N j z :=
    div_nonneg (weightAt_nonneg _ _) (mass_pos hn _).le
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (add_nonneg (b _) (b _)) (by norm_num))).mp
  rw [pair_sq hn]
  nlinarith [sq_nonneg (density N m z - density N n z)]

theorem transition_pair (hn : 0 < N) (k q : ℕ) (A : ℂ → ℂ) :
    transition N k q A =
    ∫ z in domain N, A z * pair N (N-(k-q)) (N-k) z := by
  rw [transition_eq hn,test,gram,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [wave,wave,map_pow,metric_eq hn,pair,mixed]
  ring

theorem pair_int (h : ContinuousOn A (closed N)) (m n : ℕ) :
    IntegrableOn (fun z => A z * pair N m n z) (domain N) := by
  have c : Continuous (pair N m n) := by unfold pair mixed gaussian; fun_prop
  exact ((h.mul c.continuousOn).integrableOn_compact
    (isCompact_closedBall (0:ℂ) (cutoff N))).mono_set ball_subset_closedBall

theorem contractive (hn : 0 < N) (k q : ℕ) (he : 0 ≤ ε)
    (h : ∀ z ∈ domain N, ‖A z‖ ≤ ε) : ‖transition N k q A‖ ≤ ε := by
  let m := N-(k-q)
  let n := N-k
  have i := (density_int N m).integrableOn (s := domain N)
  have j := (density_int N n).integrableOn (s := domain N)
  rw [transition_pair hn]
  refine (norm_integral_le_of_norm_le (((i.add j).div_const 2).const_mul ε) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet (domain N) from measurableSet_ball)]
      with z hz
    rw [norm_mul]
    exact mul_le_mul (h _ hz) (pair_bound hn m n z) (norm_nonneg _) he
  simp only [Pi.add_apply,integral_const_mul,integral_div,integral_add i j,density_total hn]
  exact le_of_eq (by ring)

theorem stable (hn : 0 < N) (k q : ℕ) (he : 0 ≤ ε)
    (hA : ContinuousOn A (closed N)) (hB : ContinuousOn B (closed N))
    (h : ∀ z ∈ domain N, ‖A z - B z‖ ≤ ε) :
    ‖transition N k q A - transition N k q B‖ ≤ ε := by
  have e : transition N k q A - transition N k q B =
      transition N k q (fun z => A z - B z) := by
    rw [transition_pair hn,transition_pair hn,transition_pair hn,
      ← integral_sub (pair_int hA _ _) (pair_int hB _ _)]
    simp_rw [sub_mul]
  rw [e]
  exact contractive hn k q he h

end
end Theory.Droplet.Flux.Position
