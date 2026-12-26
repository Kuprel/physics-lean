import Mathlib
import math.Irreducible

/-!
# A pair of concentrating signed densities

Uniform control of the two L¹ norms is sufficient. Neither dilations
of a fixed profile nor a common rate of concentration are needed.
-/
namespace Theory.ConcentratingPairs
open MeasureTheory Filter Topology Metric Set
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
  {μ : Measure X} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

structure Cluster (μ : Measure X) (f : ℕ → X → ℝ) (a : X) (q : ℝ) : Prop where
  measurable : ∀ n, Measurable (f n)
  finite : ∀ n, Integrable (f n) μ
  mass : ∀ n, (∫ x, f n x ∂μ) = q
  shrink : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, f n x ≠ 0 → dist x a < δ

def Controlled (μ : Measure X) (f : ℕ → X → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, (∫ x, ‖f n x‖ ∂μ) ≤ C

variable {f g : ℕ → X → ℝ} {a b : X} {p q : ℝ}

theorem Cluster.controlled (hf : Cluster μ f a p)
    (hs : ∀ n, (∀ x, 0 ≤ f n x) ∨ (∀ x, f n x ≤ 0)) : Controlled μ f := by
  refine ⟨|p| + 1, by positivity, ?_⟩
  intro n
  rcases hs n with h|h
  · simp only [Real.norm_of_nonneg (h _), hf.mass]
    linarith [le_abs_self p]
  · simp only [Real.norm_of_nonpos (h _), integral_neg, hf.mass]
    linarith [neg_le_abs p]

def weight (u v : X → ℝ) (w : X × X) := u w.1 * v w.2

def pair (μ : Measure X) (u v : X → ℝ) (K : X → E) :=
  ∫ w, weight u v w • K (w.1 - w.2) ∂μ.prod μ

theorem Cluster.near (hf : Cluster μ f a p) (hg : Cluster μ g b q)
    {s : Set X} (hs : s ∈ 𝓝 (a-b)) :
    ∀ᶠ n in atTop, ∀ w : X × X, weight (f n) (g n) w ≠ 0 → w.1 - w.2 ∈ s := by
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [hf.shrink (δ/2) (by positivity), hg.shrink (δ/2) (by positivity)]
    with n fn gn w hw
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hw
  apply h
  rw [mem_ball]
  exact lt_of_le_of_lt (dist_sub_sub_le _ _ _ _) (by linarith [fn w.1 hx,gn w.2 hy])

theorem weight_int (hf : Cluster μ f a p) (hg : Cluster μ g b q) (n : ℕ) :
    Integrable (weight (f n) (g n)) (μ.prod μ) := (hf.finite n).mul_prod (hg.finite n)

variable [SFinite μ]

theorem weight_mass (hf : Cluster μ f a p) (hg : Cluster μ g b q) (n : ℕ) :
    (∫ w, weight (f n) (g n) w ∂μ.prod μ) = p*q := by
  unfold weight
  rw [integral_prod_mul, hf.mass, hg.mass]

/-- The same argument covers the potential and the vector force. -/
theorem limit [SecondCountableTopology X] [BorelSpace X] (hf : Cluster μ f a p) (hg : Cluster μ g b q)
    (cf : Controlled μ f) (cg : Controlled μ g)
    {K : X → E} [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (meas : Measurable K) (hc : ContinuousAt K (a-b)) :
    Tendsto (fun n => pair μ (f n) (g n) K) atTop (𝓝 ((p*q) • K (a-b))) := by
  obtain ⟨C,hC,F⟩ := cf
  obtain ⟨D,hD,G⟩ := cg
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := ε / (2*C*D)
  have hp : 0 < η := by unfold η; positivity
  filter_upwards [hf.near hg (hc.preimage_mem_nhds (ball_mem_nhds _ hp))] with n h
  let W := weight (f n) (g n)
  let B := fun w : X × X => W w • (K (w.1-w.2) - K (a-b))
  have hi : Integrable W (μ.prod μ) := weight_int hf hg n
  have hmaj (w : X × X) : ‖B w‖ ≤ ‖W w‖ * η := by
    unfold B; rw [norm_smul]
    by_cases hw : W w = 0
    · simp [hw]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp (h w hw)).le)
      (norm_nonneg _)
  have hb : Integrable B (μ.prod μ) := by
    refine (hi.norm.mul_const η).mono' ?_ (ae_of_all _ hmaj)
    have hw : Measurable W :=
      ((hf.measurable n).comp measurable_fst).mul ((hg.measurable n).comp measurable_snd)
    exact (hw.smul ((meas.comp (measurable_fst.sub measurable_snd)).sub
      measurable_const)).aestronglyMeasurable
  have split : pair μ (f n) (g n) K =
      (∫ w, B w ∂μ.prod μ) + (p*q) • K (a-b) := by
    have e := integral_add hb (hi.smul_const (K (a-b)))
    rw [integral_smul_const, show (∫ w, W w ∂μ.prod μ) = p*q from weight_mass hf hg n] at e
    rw [← e]
    apply integral_congr_ae
    filter_upwards with w
    simp [B,W,smul_sub]
  have hw : (∫ w, ‖W w‖ ∂μ.prod μ) ≤ C*D := by
    simp only [W, weight, norm_mul]
    rw [integral_prod_mul (fun x => ‖f n x‖) (fun y => ‖g n y‖)]
    exact mul_le_mul (F n) (G n) (integral_nonneg fun _ => norm_nonneg _) hC.le
  rw [dist_eq_norm,split,add_sub_cancel_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.norm.mul_const η)
    (ae_of_all _ hmaj)) ?_
  rw [integral_mul_const]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw hp.le)
    (by unfold η; field_simp; linarith)

end
end Theory.ConcentratingPairs
