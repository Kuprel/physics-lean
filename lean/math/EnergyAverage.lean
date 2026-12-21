import math.EnergyPositive

/-!
# Positivity of an averaged kernel

Compare a nearly optimal finite predictor with its perturbation
at a single point. Integrating the resulting lower bound is enough
to control the quadratic form of the whole probability measure.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open WilsonForms WilsonForms.Combo
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {M : ℝ}

variable (i : ∀ x, Integrable (K x) μ) (s : ∀ u v, K u v = K v u)
  (p : ∀ v, 0 ≤ pair K v v) (b : ∀ x, K x x ≤ M)
  (m : Integrable (fun x => ∫ y, K x y ∂μ) μ)
include i s p b m
variable [Nonempty X]

theorem averaged_bound {a : ℝ} (t : 0 < a) :
    -a^2 - a*(M+1) ≤ 2 * ∫ x, ∫ y, K x y ∂μ ∂μ := by
  have d := payoff_bdd i s p b
  have q : 0 ≤ sSup (range (payoff μ K)) := payoff_nonneg d
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨_,⟨v,rfl⟩,z⟩ := exists_lt_of_lt_csSup
    (show (range (payoff μ K)).Nonempty from ⟨_,mem_range_self (atom x)⟩)
    (sub_lt_self _ (sq_pos_of_pos t))
  have f (u : X) : 2*pair K v (atom u) - a*(M+1) ≤ 2 * ∫ y, K u y ∂μ := by
    have k := le_csSup d (mem_range_self (f:=payoff μ K) (sub v a (atom u)))
    rw [add_point i s] at k
    apply le_of_mul_le_mul_left _ t
    linarith only [k,z,mul_le_mul_of_nonneg_left (b u) (sq_nonneg a)]
  have r := integral_mono (((response_finite i v).const_mul 2).sub (integrable_const _))
    (m.const_mul 2) f
  simp only [Pi.sub_apply] at r
  rw [integral_sub ((response_finite i v).const_mul 2) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,integral_const_mul] at r
  unfold payoff response at z q
  linarith only [z,q,p v,r]

theorem averaged_nonneg : 0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
  suffices k : 0 ≤ 2 * ∫ x, ∫ y, K x y ∂μ ∂μ by linarith only [k]
  have u : Tendsto (fun a : ℝ => -a^2-a*(M+1)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun a : ℝ => -a^2-a*(M+1)) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply le_of_tendsto u
  filter_upwards [eventually_mem_nhdsWithin] with a t
  exact averaged_bound i s p b m t

end
end Theory.RadialEnergy
