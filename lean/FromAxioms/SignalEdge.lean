import FromAxioms.SignalLaw
import FromAxioms.TimeShift

/-!
# Scalar analytic continuation of translated products

Give the tests different simultaneous time translations, with velocities
increasing in their order in the word. The vacuum matrix element is
the real boundary of an integral throughout a complex half-plane.
-/
namespace FromAxioms.SignalEdge
open Filter Topology MeasureTheory Complex
open SignalLaw (Law point)
open TimeGaps (line positions speed gaps)
open SectionDecay (Times Tests q tail)
open TimeShift (tests)
open SharpAnalytic (vec tube)
open ScalarHamiltonian (K vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

variable (X : K A)
def lineValue (F : Tests k) (z : ℂ) (r : Times k) := ⟪X,vec A (line r z) (q r F)⟫_ℂ
def projected (F : Tests k) (z : ℂ) := ∫ r, lineValue A X F z r
def E (F : Tests k) := projected A (vacuum A) F
def motion (F : Tests k) (x : ℝ) := tests (x • speed) F
def W (F : Tests k) (x : ℝ) := TimeBoost.form A k (motion F x)

theorem member (r : Times k) {z : ℂ} (p : z.im < 0) : line r z ∈ tube k := by
  rw [← TimeGaps.re_im]
  exact TimeGaps.below _ (neg_pos.mpr p)

theorem growth (r : Times k) (z : ℂ) {R : ℝ} (h : ‖z‖ ≤ R) :
    1+‖gaps 0 (line r z)‖ ≤ (3+2*‖@speed k‖*R) * (1+‖r‖) := by
  have a : 0 ≤ R := (norm_nonneg z).trans h
  have b : ‖line r z‖ ≤ ‖r‖+‖@speed k‖*R := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [line]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_real,norm_real]
    exact add_le_add (norm_le_pi_norm r i) (mul_le_mul (norm_le_pi_norm speed i) h
      (norm_nonneg z) (norm_nonneg _))
  linarith only [TimePlane.norm_gaps (line r z),b,norm_nonneg r,
    mul_nonneg (mul_nonneg (norm_nonneg (@speed k)) a) (norm_nonneg r)]

theorem cont (F : Tests k) {z : ℂ} (p : z.im < 0) : Continuous (lineValue A X F z) := by
  have l : Continuous (fun r : Times k => line r z) := by
    apply continuous_pi
    intro i
    unfold line
    fun_prop
  exact continuous_iff_continuousAt.mpr fun r =>
    continuousAt_const.inner ((SharpAnalytic.joint_vec A (member r p) (q r F)).comp
      (x := r) (f := fun u => (line u z,q u F))
      (l.prodMk (SectionDecay.joint.comp (continuous_id.prodMk continuous_const))).continuousAt)

theorem major (F : Tests k) {z : ℂ} (hz : z.im < 0) :
    ∃ (S : Set ℂ) (C : ℝ), S ∈ 𝓝 z ∧
      ∀ w ∈ S, w.im < 0 ∧ ∀ r, ‖lineValue A X F w r‖ ≤ tail r * C := by
  have p : 0 < -z.im := neg_pos.mpr hz
  let y := min (-z.im/4) 1
  let R := ‖z‖+1
  have b : 0 < y := lt_min (by positivity) one_pos
  let S := {w : ℂ | 2*y < -w.im ∧ ‖w‖ < R}
  have d : S ∈ 𝓝 z := inter_mem
    (continuous_im.neg.continuousAt.eventually (lt_mem_nhds
      (show 2*y < -z.im by linarith [show y ≤ -z.im/4 from min_le_left _ _])))
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖z‖ < R by unfold R; linarith)))
  have m (w : ℂ) (h : w ∈ S) : 0 < -w.im := by linarith [h.1]
  obtain ⟨C,_,e⟩ := TimeSample.projection_bound A X F (L := 3+2*‖@speed k‖*R)
    (by unfold R; positivity) b (min_le_right _ _)
  refine ⟨S,C,d,fun w h => ⟨neg_pos.mp (m w h),fun r => e r _ ?_ (growth r w h.2.le)⟩⟩
  intro i
  rw [← TimeGaps.re_im]
  exact le_trans (by linarith [h.1] : y ≤ -w.im / 2) (TimeGaps.depth _ (m w h) i)

theorem integrable (F : Tests k) {z : ℂ} (p : z.im < 0) :
    Integrable (lineValue A X F z) volume := by
  obtain ⟨S,C,h,d⟩ := major A X F p
  exact (SectionDecay.integrable.mul_const C).mono' (cont A X F p).aestronglyMeasurable
    (ae_of_all _ (d z (mem_of_mem_nhds h)).2)

theorem analytic (F : Tests k) : DifferentiableOn ℂ (projected A X F) HeatBoundary.lower := by
  intro z hz
  obtain ⟨S,C,d,h⟩ := major A X F (show z.im < 0 from hz)
  refine DifferentiableAt.differentiableWithinAt (VectorIntegral.analytic_integral
    (F := lineValue A X F) d (fun w p => (cont A X F (h w p).1).aestronglyMeasurable)
    (fun r w p => ?_) (SectionDecay.integrable.mul_const C) (fun r w p => (h w p).2 r))
  have l : Differentiable ℂ (line r) := by
    apply differentiable_pi.mpr
    intro i
    unfold line
    fun_prop
  exact (innerSL ℂ X).differentiableAt.comp w
    ((SharpAnalytic.diff_vec A (member r (h w p).1) _).comp w (l w))

theorem translate (F : Tests k) (x : ℝ) {y : ℝ} (p : 0 < y) (u : y ≤ 2) :
    projected A X F (point x y) =
      ⟪X,TimeKernel.J (TimeVectors.kernel A k) (motion F x) y⟫_ℂ := by
  rw [TimeKernel.J,← integral_inner (TimeKernel.integrable (TimeVectors.family A k) _ p u)]
  conv_rhs => rw [← integral_add_right_eq_self _ (x • speed)]
  unfold projected
  congr 1
  funext r
  rw [TimeVectors.value A _ p,motion,TimeShift.restrict,lineValue,← TimeGaps.re_im]
  simp only [point,sub_re,sub_im,mul_I_re,mul_I_im,ofReal_im,ofReal_re,neg_zero,sub_zero,
    zero_sub,neg_neg]
  rfl

theorem motion_cont (F : Tests k) : Continuous (motion F) :=
  (TimeShift.test_cont F).comp (continuous_id.smul continuous_const)

private theorem projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b c : H) {d u : ℝ} (h : dist c b ≤ d*u) :
    ‖⟪a,b⟫_ℂ - ⟪a,c⟫_ℂ‖ ≤ ‖a‖ * d * u := by
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [← dist_eq_norm,dist_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem projected_law (F : Tests k) :
    Law (projected A X F) (fun x => ⟪X,TimeVectors.vector A k (motion F x)⟫_ℂ) := by
  obtain ⟨C,c,e⟩ := (TimeKernel.convergence (TimeVectors.family A k)).1
  refine ⟨analytic A X F,continuous_const.inner
    ((map_continuous (TimeVectors.vector A k)).comp (motion_cont F)),
    1,one_pos,fun x => ‖X‖ * C (motion F x),continuous_const.mul (c.comp (motion_cont F)),
    fun x => ⟨mul_nonneg (norm_nonneg _) (e _).1,fun y p u => ?_⟩⟩
  rw [translate A X F x p (u.trans one_le_two)]
  exact projection X _ _ ((e (motion F x)).2 y p u)

theorem law (F : Tests k) : Law (E A F) (W A F) :=
  projected_law A (vacuum A) F

end
end FromAxioms.SignalEdge
