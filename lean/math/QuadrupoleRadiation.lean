import math.QuadrupoleSource
import math.FarField

/-! # Far-zone limit of the retarded stress integral in the slow-source regime -/
namespace Theory.QuadrupoleSource
open Matrix MeasureTheory SolidAngle Filter Topology QuadrupoleAverage
open TransverseTrace (M TT)
open SchrodingerMath.Born (phase_shift ratio)
open scoped Matrix.Norms.Operator
noncomputable section

def projector (x : S) : M →L[ℝ] M := LinearMap.toContinuousLinearMap
  { toFun := TT (ray x)
    map_add' := by
      intro A B
      rw [← sub_neg_eq_add,TransverseTrace.subtract,
        show TT (ray x) (-B) = - TT (ray x) B by
          simpa using TransverseTrace.linear (ray x) (-1) B,sub_neg_eq_add]
    map_smul' := TransverseTrace.linear (ray x) }

namespace Source
variable (s : Source)

/-- The spatial stress is continuous in spacetime with a common integrable
majorant and a fixed radius of support. -/
structure Compact : Prop where
  cont : ∀ i j, Continuous (fun p : ℝ × V => s.T p.1 p.2 i j)
  radius : ∃ R : ℝ, ∀ t y, R < ‖y‖ → s.T t y = 0
  bound : ∃ b : V → ℝ, Integrable b ∧ ∀ t y i j, ‖s.T t y i j‖ ≤ b y

/-- The retarded integral times the observation radius. The reference
time τ is the emission time at the origin. ε scales the light-crossing
delay within the source in units of its timescale. -/
def retarded (c τ ε r : ℝ) (x : S) : M :=
  of fun i j => ∫ y : V, (r / ‖r • x.val - y‖) *
    s.T (τ + ε * (r - ‖r • x.val - y‖) / c) y i j

theorem leading (hs : s.Compact) (c τ : ℝ) (x : S) {ε : ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => s.retarded c τ (ε r) r x) atTop (𝓝 (s.stress τ)) := by
  obtain ⟨R,hR⟩ := hs.radius
  obtain ⟨b,hb,hle⟩ := hs.bound
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [retarded,stress,of_apply]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 2*b y)
    ?_ ?_ (hb.const_mul 2) ?_
  · filter_upwards with r
    have h := (hs.cont i j).measurable
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop)
      (h.comp (f := fun y : V => (τ + ε r * (r - ‖r • x.val - y‖)/c,y)) (by fun_prop))
  · filter_upwards [eventually_gt_atTop (2*R),eventually_gt_atTop 0] with r hr hr0
    filter_upwards with y
    by_cases hy : R < ‖y‖
    · have h0 := (norm_nonneg _).trans (hle τ y i j)
      simp only [hR _ y hy,Matrix.zero_apply,mul_zero,norm_zero]
      positivity
    have h := norm_sub_norm_le (r • x.val) y
    rw [norm_smul,Real.norm_of_nonneg hr0.le,SolidAngle.norm,mul_one] at h
    rw [norm_mul]
    refine mul_le_mul ?_ (hle _ _ i j) (norm_nonneg _) (by norm_num)
    rw [norm_div,Real.norm_of_nonneg hr0.le,Real.norm_of_nonneg (norm_nonneg _),
      div_le_iff₀ (by linarith)]
    linarith
  · filter_upwards with y
    have h1 : Tendsto (fun r : ℝ => r / ‖r • x.val - y‖) atTop (𝓝 1) := by
      simpa [inv_div] using (ratio (SolidAngle.norm x) y).inv₀ one_ne_zero
    have h2 : Tendsto (fun r : ℝ => τ + ε r * (r - ‖r • x.val - y‖)/c) atTop
        (𝓝 τ) := by
      simpa using (((he.mul (phase_shift (SolidAngle.norm x) y).neg).div_const c).const_add τ)
    have h3 := (hs.cont i j).continuousAt.tendsto.comp
      (h2.prodMk_nhds (tendsto_const_nhds (x := y)))
    simpa [Function.comp_def] using h1.mul h3

def wave (G c r t : ℝ) (x : S) :=
  (2*G/(r*c^4)) • TT (ray x) (deriv (deriv s.Q) (t-r/c))

/-- The coefficient of the outgoing 1/r field from the linearized retarded
Green function is twice G/c⁴ times the projected quadrupole acceleration. -/
theorem far_zone (hs : s.Compact) (G c τ : ℝ) (x : S) {ε : ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => (4*G/c^4) • TT (ray x) (s.retarded c τ (ε r) r x))
      atTop (𝓝 ((2*G/c^4) • TT (ray x) (deriv (deriv s.Q) τ))) := by
  rw [s.acceleration, TransverseTrace.drops_trace (unit_ray x), TransverseTrace.linear,
    smul_smul,show 2*G/c^4*2 = 4*G/c^4 by ring]
  exact ((projector x).continuous.continuousAt.tendsto.comp
    (s.leading hs c τ x he)).const_smul _

end Source
end
end Theory.QuadrupoleSource
