import FromAxioms.StripIntegral
import FromAxioms.PhysicalSources

/-!
# Exterior boundary exchange from the regular half turn

A spectral sample stores the dimensionless frequency and both packets'
amplitudes on each side. The half turn is imposed for each individual
packet. It fixes the relative factor in a product, which yields the
full thermal strip for its two orderings. The measure need have neither
a discrete spectrum nor finite support.
-/
namespace FromAxioms
noncomputable section
open Filter Topology MeasureTheory ModularStrip SourceNode
open scoped ComplexConjugate

namespace HorizonModes

abbrev Mark := ℝ × (ℂ × ℂ) × (ℂ × ℂ)

def turn (x : Mark) := (Real.exp (-x.1/2) : ℂ)
def forward (x : Mark) := conj x.2.1.1 * x.2.1.2
def backward (x : Mark) := conj x.2.2.1 * x.2.2.2
def budget (x : Mark) := ‖x.2.1.1‖^2 + ‖x.2.1.2‖^2
def read (x : Mark) (t : ℝ) :=
  forward x * Complex.exp (-x.1 * edge t) + backward x * Complex.exp (x.1 * edge t)
def kernel (x : Mark) (z : ℂ) :=
  forward x * Complex.exp (-x.1 * z) + conj (forward x) * Complex.exp (-x.1 * (1-z))

def matched (x : Mark) : Prop :=
  0 ≤ x.1 ∧ x.2.2.1 = turn x * conj x.2.1.1 ∧ x.2.2.2 = turn x * conj x.2.1.2

theorem detailed {x : Mark} (h : matched x) :
    backward x = conj (forward x) * Complex.exp (-x.1) := by
  have half : Complex.exp (-(x.1:ℂ)) = turn x * turn x := by
    rw [turn,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [backward,h.2.1,h.2.2,half,forward]
  simp only [turn,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem left {x : Mark} (h : matched x) (t : ℝ) : kernel x (edge t) = read x t := by
  rw [kernel,read,detailed h,
    show -(x.1:ℂ) * (1-edge t) = -x.1 + x.1 * edge t by ring,Complex.exp_add,mul_assoc]

theorem right (x : Mark) (t : ℝ) :
    kernel x (1 + edge t) = conj (kernel x (edge t)) := by
  have e : conj (edge t) = -edge t := by simp [edge]
  simp only [kernel,map_add,map_mul,map_sub,← Complex.exp_conj,map_neg,
    Complex.conj_ofReal,e,map_one,starRingEnd_self_apply]
  rw [add_comm]
  congr 3 <;> ring

theorem bound {x : Mark} (hx : 0 ≤ x.1) {z : ℂ} (hz : z ∈ strip) :
    ‖kernel x z‖ ≤ budget x := by
  have le {w : ℂ} (hw : 0 ≤ w.re) : ‖Complex.exp (-x.1 * w)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [mul_nonneg hx hw]
  have mem : z.re ∈ Set.Icc (0:ℝ) 1 := hz
  unfold kernel
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine (add_le_add (mul_le_of_le_one_right (norm_nonneg _) (le mem.1))
    (mul_le_of_le_one_right (norm_nonneg _) (le (w := 1-z) (by simpa using mem.2)))).trans ?_
  rw [forward,budget,norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖x.2.1.1‖ - ‖x.2.1.2‖)]

theorem continuous : Continuous (Function.uncurry kernel) := by
  unfold Function.uncurry kernel forward
  fun_prop

end HorizonModes
open HorizonModes

/-- The clock is in units of the regular Euclidean period. Its two
exterior readings are compared after half a turn. The real-time reading
is recovered by exhausting finite bands. -/
def SourceNode.A19.horizonModes (f : ℝ → ℂ) : Prop :=
  ∃ μ : Measure Mark, (∀ᵐ x ∂μ, matched x) ∧ Integrable budget μ ∧
    ∀ t, Tendsto (fun n : ℕ => ∫ x in Metric.closedBall 0 (n:ℝ), read x t ∂μ)
      atTop (𝓝 (f t))

namespace HorizonModes

theorem boundary {f : ℝ → ℂ} (h : A19.horizonModes f) :
    Boundary f (fun t => conj (f t)) := by
  obtain ⟨μ,matchModes,hb,ht⟩ := h
  have regular : Regular (fun z => ∫ x, kernel x z ∂μ) := by
    refine StripIntegral.regular HorizonModes.continuous ?_ hb ?_
    · filter_upwards with x
      apply Differentiable.differentiableOn
      unfold kernel
      fun_prop
    filter_upwards [matchModes] with x hx z hz using bound hx.1 hz
  have edgeValue (t : ℝ) : (∫ x, kernel x (edge t) ∂μ) = f t := by
    have hi : Integrable (fun x => kernel x (edge t)) μ :=
      hb.mono' (HorizonModes.continuous.comp
        (continuous_id.prodMk (continuous_const (y := edge t)))).aestronglyMeasurable
        (matchModes.mono fun x hx => bound hx.1 (left_mem t))
    have cover : AECover μ atTop (fun n : ℕ => Metric.closedBall 0 (n:ℝ)) :=
      aecover_closedBall tendsto_natCast_atTop_atTop
    apply tendsto_nhds_unique_of_eventuallyEq
      (cover.integral_tendsto_of_countably_generated hi) (ht t)
    filter_upwards with n
    exact integral_congr_ae ((ae_restrict_of_ae matchModes).mono fun x hx => left hx t)
  refine ⟨_,regular,edgeValue,fun t => ?_⟩
  change _ = conj (f t)
  rw [← edgeValue t,← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun x => right x t)

end HorizonModes
end
end FromAxioms
