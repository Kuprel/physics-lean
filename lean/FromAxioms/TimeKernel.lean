import FromAxioms.SectionTransport
import FromAxioms.VectorEdge

/-!
# Smearing a multilinear spatial kernel in real time

A kernel is holomorphic in one complex direction. Measurability in
transverse directions suffices, allowing a restriction to a time order
preserved by that direction. The polynomial estimate gives control
both for moving times and for moving tests.
-/
namespace FromAxioms.TimeKernel
open SectionDecay SectionTransport
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Kernel (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Times k → ℝ → Operator k E

def Bound (W : Kernel k E) (d : ℕ) (B : ℝ) : Prop :=
  ∀ (t : Times k) (g : Profiles k) (y : ℝ), 0 < y → y ≤ 2 →
    ‖W t y g‖ * y^d ≤ B * (1+‖t‖)^d * ∏ i, ‖g i‖

structure Family (W : Kernel k E) (v : Times k) : Prop where
  meas : ∀ (a b : Times k) (F : Tests k) (y : ℝ), 0 < y → y ≤ 2 →
    AEStronglyMeasurable (fun t => W (t+a) y (q (t-b) F)) volume
  analytic : ∀ t g (z : ℂ), z.im < 0 →
    DifferentiableAt ℂ (fun w : ℂ => W (t+w.re • v) (-w.im) g) z
  bound : ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ Bound W d B

def J (W : Kernel k E) (F : Tests k) (y : ℝ) := ∫ t, W t y (q t F)

variable {W : Kernel k E} {d : ℕ} {v : Times k} {B y : ℝ}

def A (d : ℕ) (B R : ℝ) (F : Tests k) :=
  (B*(1+R)^d) * ((1+R)^(d+(k+1)) * budget (d+(k+1)) F)

theorem A_nonneg (d : ℕ) (b : 0 ≤ B) {R : ℝ} (r : 0 ≤ R) (F : Tests k) :
    0 ≤ A d B R F := by
  unfold A
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (budget_nonneg _ _))

theorem continuous_A (d : ℕ) (B R : ℝ) : Continuous (A (k := k) d B R) :=
  continuous_const.mul (continuous_const.mul (continuous_budget _))

theorem estimate (h : Bound W d B) (b : 0 ≤ B) (t : Times k) (F : Tests k)
    (p : 0 < y) (u : y ≤ 2) {R : ℝ} {a c : Times k} (ha : ‖a‖ ≤ R) (hc : ‖c‖ ≤ R) :
    ‖W (t+a) y (q (t-c) F)‖ * y^d ≤ tail t * A d B R F := by
  have e : 1+‖t+a‖ ≤ (1+R)*(1+‖t‖) := by
    have m := shift (t+a) a
    rw [add_sub_cancel_right] at m
    exact m.trans (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
  have r := (norm_nonneg _).trans ha
  have m : (1+‖t‖)^d * ∏ i, ‖q (t-c) F i‖ ≤
      tail t * ((1+R)^(d+(k+1)) * budget (d+(k+1)) F) := by
    refine (majorant d t c F).trans ?_
    have j := budget_nonneg (d+(k+1)) F
    have l := tail_nonneg t
    gcongr
  refine (h _ _ y p u).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e d) b)
    (Finset.prod_nonneg fun i _ => norm_nonneg (q (t-c) F i))).trans ?_
  rw [mul_pow,← mul_assoc B, mul_assoc (B * _)]
  refine (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq ?_
  rw [A,mul_left_comm]

theorem local_estimate (h : Bound W d B) (b : 0 ≤ B) (t : Times k) (F : Tests k)
    {δ : ℝ} (j : 0 < δ) (p : δ ≤ y) (u : y ≤ 2)
    {R : ℝ} {a c : Times k} (ha : ‖a‖ ≤ R) (hc : ‖c‖ ≤ R) :
    ‖W (t+a) y (q (t-c) F)‖ ≤ tail t * (A d B R F / δ^d) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le p d) (norm_nonneg _)).trans
    (estimate h b t F (j.trans_le p) u ha hc)

theorem centered (h : Bound W d B) (b : 0 ≤ B) (t : Times k) (F : Tests k)
    (p : 0 < y) (u : y ≤ 2) : ‖W t y (q t F)‖ * y^d ≤ tail t * A d B 0 F := by
  simpa only [add_zero,sub_zero] using
    estimate h b t F p u (norm_zero (E := Times k)).le (norm_zero (E := Times k)).le

theorem measurable (h : Family W v) (F : Tests k) (p : 0 < y) (u : y ≤ 2) :
    AEStronglyMeasurable (fun t => W t y (q t F)) volume := by
  simpa only [add_zero,sub_zero] using h.meas 0 0 F y p u

theorem integrable (h : Family W v) (F : Tests k) (p : 0 < y) (u : y ≤ 2) :
    Integrable (fun t => W t y (q t F)) volume := by
  obtain ⟨m,C,b,l⟩ := h.bound
  refine (SectionDecay.integrable.mul_const (A m C 0 F/y^m)).mono'
    (measurable h F p u) (Eventually.of_forall fun t => ?_)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact centered l b t F p u

theorem control (h : Family W v) : ∃ d, VectorEdge.Control (J W) d := by
  obtain ⟨m,C,b,l⟩ := h.bound
  refine ⟨m,fun F => (∫ t : Times k, tail t) * A m C 0 F,
    continuous_const.mul (continuous_A _ _ _),fun F => ⟨mul_nonneg
      (integral_nonneg tail_nonneg) (A_nonneg _ b le_rfl _),fun y p u => ?_⟩⟩
  have e := u.trans one_le_two
  refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_pos p m).le).trans ?_
  dsimp only
  rw [← integral_mul_const,← integral_mul_const]
  exact integral_mono ((integrable h F p e).norm.mul_const _)
    (SectionDecay.integrable.mul_const _) fun t => centered l b t F p e

theorem continuous (h : Family W v) (p : 0 < y) (u : y ≤ 2) :
    Continuous (fun F => J W F y) := by
  obtain ⟨m,C,b,l⟩ := h.bound
  refine continuous_iff_continuousAt.mpr fun F => continuousAt_of_dominated
    (F := fun G t => W t y (q t G)) (Eventually.of_forall fun G => measurable h G p u) ?_
    (SectionDecay.integrable.mul_const ((A m C 0 F+1)/y^m)) (Eventually.of_forall fun t =>
      ((map_continuous (W t y)).comp
        (joint.comp (continuous_const.prodMk continuous_id))).continuousAt)
  filter_upwards [((continuous_A m C 0).tendsto F).eventually_lt_const (lt_add_one _)] with G hG
  refine Eventually.of_forall fun t => ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (centered l b t G p u).trans (mul_le_mul_of_nonneg_left hG.le (tail_nonneg t))

end
end FromAxioms.TimeKernel
