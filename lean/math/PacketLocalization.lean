import Mathlib
import math.Irreducible

/-!
# Local averages of Hilbert space valued functions

Normalize each spatial weight against the same measure. The estimate
uses the oscillation on its support and is independent of the maximum
height of the weight. The limit also permits varying the time.
-/
namespace Theory.PacketLocalization
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Metric Set

variable {Y E : Type} [MetricSpace Y] [MeasurableSpace Y] (μ : Measure Y)

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem shrinks : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Weights (μ : Measure Y) (a : Y) where
  val : ℕ → Y → ℝ
  regular : ∀ n, Continuous (val n)
  positive : ∀ n y, 0 ≤ val n y
  mass : ∀ n, ∫ y, val n y ∂μ = 1
  outside : ∀ n y, radius n ≤ dist y a → val n y = 0

variable [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure μ]

section Construction
variable [μ.IsOpenPosMeasure] (a : Y)

def bump (a : Y) (n : ℕ) (y : Y) := expNegInvGlue (radius n ^ 2 - dist y a ^ 2)

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem regular_bump (n : ℕ) : Continuous (bump a n) :=
  (expNegInvGlue.contDiff (n := ⊤)).continuous.comp
    (continuous_const.sub ((continuous_id.dist continuous_const).pow 2))

theorem mass_pos (n : ℕ) : 0 < ∫ y, bump a n y ∂μ := by
  refine (regular_bump a n).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (.of_compactSpace _) (fun _ => expNegInvGlue.nonneg _) (x := a) ?_
  apply (expNegInvGlue.pos_of_pos _).ne'
  simpa using pow_pos (radius_pos n) 2

def normalized : Weights μ a where
  val n y := bump a n y / ∫ z, bump a n z ∂μ
  regular n := (regular_bump a n).div_const _
  positive n _ := div_nonneg (expNegInvGlue.nonneg _) (mass_pos μ a n).le
  mass n := by rw [integral_div,div_self (mass_pos μ a n).ne']
  outside n y h := by
    have e := pow_le_pow_left₀ (radius_pos n).le h 2
    rw [bump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr e),zero_div]

end Construction

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ} {a : Y} (w : Weights μ a)

theorem Weights.integrable (n : ℕ) : Integrable (w.val n) μ :=
  (w.regular n).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Weights.error (n : ℕ) {f : Y → E} (c : Continuous f) {v : E} {ε : ℝ}
    (b : ∀ y ∈ ball a (radius n), dist (f y) v ≤ ε) :
    dist (∫ y, w.val n y • f y ∂μ) v ≤ ε := by
  have eq : (∫ y, w.val n y • f y ∂μ) - v = ∫ y, w.val n y • (f y - v) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub (f := fun y => w.val n y • f y) (g := fun y => w.val n y • v)
      ((w.regular n).smul c |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((w.regular n).smul continuous_const |>.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_smul_const,w.mass,one_smul]
  rw [dist_eq_norm_sub,eq]
  refine (norm_integral_le_of_norm_le ((w.integrable n).mul_const ε) ?_).trans_eq ?_
  · refine Eventually.of_forall fun y => ?_
    by_cases h : y ∈ ball a (radius n)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.positive _ _),← dist_eq_norm_sub]
      exact mul_le_mul_of_nonneg_left (b _ h) (w.positive _ _)
    rw [w.outside n y (le_of_not_gt h),zero_smul,norm_zero,zero_mul]
  rw [integral_mul_const,w.mass,one_mul]

theorem Weights.joint {Z : Type} [TopologicalSpace Z] {f : Z → Y → E}
    (c : Continuous fun z : Z × Y => f z.1 z.2) (s : Z) :
    Tendsto (fun z : ℕ × Z => ∫ y, w.val z.1 y • f z.2 y ∂μ)
      (atTop ×ˢ 𝓝 s) (𝓝 (f s a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have d := Metric.tendsto_nhds.mp (c.tendsto (s,a)) _ (half_pos e)
  rw [nhds_prod_eq] at d
  obtain ⟨p,hp,q,hq,k⟩ := eventually_prod_iff.mp d
  obtain ⟨δ,r,u⟩ := Metric.mem_nhds_iff.mp hq
  filter_upwards [tendsto_fst.eventually (shrinks.eventually (gt_mem_nhds r)),
    tendsto_snd.eventually hp] with z hz hs
  exact (w.error z.1 (f := f z.2) (v := f s a)
    (c.comp (continuous_const.prodMk continuous_id))
    (fun y hy => (k hs (u (mem_ball.mpr ((mem_ball.mp hy).trans hz)))).le)).trans_lt
      (half_lt_self e)

end
end Theory.PacketLocalization
