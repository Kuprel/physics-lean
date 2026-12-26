import Mathlib
import math.Irreducible

/-!
# The connection law from comparison of neighboring charged fields

Write q for the charge in units with ℏ = 1. Given a real connection
evaluated on a curve's tangent, transport is the unique solution of
the parallel equation. Covariance on arbitrarily short segments then
forces the connection transformation at every tangent vector.
-/
namespace Theory.ChargedTransport
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Real
open Complex

def phase (q z : ℝ) : ℂ := Complex.exp (I * q * z)

theorem phase_zero (q : ℝ) : phase q 0 = 1 := by simp [phase]

theorem phase_add (q x y : ℝ) : phase q (x+y) = phase q x * phase q y := by
  simp [phase,mul_add,Complex.exp_add]

theorem phase_norm (q x : ℝ) : ‖phase q x‖ = 1 := by simp [phase,Complex.norm_exp]

theorem phase_ne (q x : ℝ) : phase q x ≠ 0 := Complex.exp_ne_zero _

theorem phase_deriv (q : ℝ) {z : ℝ → ℝ} {s a : ℝ} (h : HasDerivAt z a s) :
    HasDerivAt (fun t => phase q (z t)) (phase q (z s) * (I * q * a)) s :=
  (h.ofReal_comp.const_mul (I * q)).cexp

def link (q : ℝ) (A : ℝ → ℝ) (s t : ℝ) := phase q (∫ r in s..t, A r)

theorem link_self (q : ℝ) (A : ℝ → ℝ) (s : ℝ) : link q A s s = 1 := by
  simp [link,phase_zero]

theorem link_deriv (q : ℝ) {A : ℝ → ℝ} (ha : Continuous A) (s t : ℝ) :
    HasDerivAt (link q A s) (link q A s t * (I * q * A t)) t :=
  phase_deriv q (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable s t)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt)

theorem parallel_transport (q : ℝ) {A : ℝ → ℝ} (ha : Continuous A) (s : ℝ) (f : ℝ → ℂ) :
    (∀ t, HasDerivAt f (f t * (I * q * A t)) t) ↔
      ∀ t, f t = link q A s t * f s := by
  constructor
  · intro hf
    have hd (t) : HasDerivAt (fun r => f r / link q A s r) 0 t := by
      have hh := (hf t).div (link_deriv q ha s t) (phase_ne _ _)
      rw [show f t * (I * q * A t) * link q A s t -
        f t * (link q A s t * (I * q * A t)) = 0 by ring,zero_div] at hh
      exact hh
    intro t
    have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t s
    simp only [link_self,div_one] at he
    rw [mul_comm]
    exact (div_eq_iff (phase_ne _ _)).mp he
  · intro he t
    have hd := (link_deriv q ha s t).mul_const (f s)
    rw [he t,show link q A s t * f s * (I * q * A t) =
      link q A s t * (I * q * A t) * f s by ring]
    exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

def Nearby (q : ℝ) (A B χ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 s, link q B s t * phase q (χ s) = phase q (χ t) * link q A s t

theorem forced {q : ℝ} (hq : q ≠ 0) {A B χ : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B)
    {s a : ℝ} (hc : HasDerivAt χ a s) (h : Nearby q A B χ s) : B s = A s + a := by
  have hl := (link_deriv q hb s s).mul_const (phase q (χ s))
  have hr := (phase_deriv q hc).mul (link_deriv q ha s s)
  have he := hl.unique (hr.congr_of_eventuallyEq h)
  simp only [link_self,one_mul,mul_one] at he
  have hn : (I * q * phase q (χ s)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hq)) (phase_ne _ _)
  apply Complex.ofReal_injective
  rw [ofReal_add]
  apply mul_left_cancel₀ hn
  linear_combination he


theorem comparison (q : ℝ) {A B χ : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B)
    (hc : ∀ t, HasDerivAt χ (B t - A t) t) (s t : ℝ) :
    link q B s t * phase q (χ s) = phase q (χ t) * link q A s t := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hc r) ((hb.sub ha).intervalIntegrable s t)
  rw [intervalIntegral.integral_sub (hb.intervalIntegrable s t) (ha.intervalIntegrable s t)] at he
  unfold link
  rw [← phase_add,← phase_add,show (∫ r in s..t, B r) + χ s = χ t + ∫ r in s..t, A r by linarith]

theorem loop_invariance (q : ℝ) {A B χ : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B)
    (hc : ∀ t, HasDerivAt χ (B t - A t) t) {s t : ℝ} (he : phase q (χ s) = phase q (χ t)) :
    link q B s t = link q A s t := by
  apply mul_right_cancel₀ (phase_ne q (χ s))
  rw [comparison q ha hb hc,he,mul_comm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (x v : E) (t : ℝ) := x + t • v

theorem line_deriv (x v : E) (s : ℝ) : HasDerivAt (line x v) v s := by
  simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const v).const_add x)

/-- The law on every tangent follows just from comparisons near the initial point. -/
theorem connection_law {q : ℝ} (hq : q ≠ 0) {A B : E → E →L[ℝ] ℝ} {χ : E → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : ContDiff ℝ 1 χ) :
    (∀ x v, Nearby q (fun t => A (line x v t) v) (fun t => B (line x v t) v)
      (χ ∘ line x v) 0) ↔ ∀ x, B x = A x + fderiv ℝ χ x := by
  have hl (x v : E) : Continuous (line x v) := continuous_iff_continuousAt.mpr
    fun s => (line_deriv x v s).continuousAt
  have hd (x v : E) (s : ℝ) := (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    s (line_deriv x v s)
  constructor
  · intro h x
    ext v
    have he := forced hq ((ha.comp (hl x v)).clm_apply continuous_const)
      ((hb.comp (hl x v)).clm_apply continuous_const) (hd x v 0) (h x v)
    simpa [line] using he
  · intro h x v
    apply Eventually.of_forall
    intro t
    refine comparison q ((ha.comp (hl x v)).clm_apply continuous_const)
      ((hb.comp (hl x v)).clm_apply continuous_const) ?_ 0 t
    intro s
    simpa only [Function.comp_apply,h,_root_.add_apply,add_sub_cancel_left] using hd x v s


end
end Theory.ChargedTransport
