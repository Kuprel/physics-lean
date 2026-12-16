import FromAxioms.ResetMode
import FromAxioms.ResetChart
import FromAxioms.ResetCAR
import FromAxioms.SheetReadout

/-!
# The encoding and measurement share a single local mode

Normalize the smearing in the affine coordinate, with zero extension
outside the interval. The click effect is a noisy occupation test
with dark count and miss probabilities both 1/4. No postselection.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open Fano

def envelope (R s : ℝ) := pulse (chart R s) / √(mass * J R (chart R s))
def localMode (R : ℝ) := (Icc (0:ℝ) 1).indicator (envelope R)

theorem confined (R : ℝ) : tsupport (localMode R) ⊆ Icc (0:ℝ) 1 :=
  closure_minimal support_indicator_subset isClosed_Icc

theorem normalized {R : ℝ} (hr : 0 < R) :
    ∫ s in (0:ℝ)..1, (localMode R s)^2 = 1 := by
  have hc : Continuous (fun v => pulse v ^ 2 / mass) :=
    (pulse_cont.pow 2).div_const _
  have J_cont_aux (R : ℝ) : Continuous (J R) := by unfold J; fun_prop
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun s hs => chart_rate hr (show s ∈ Icc (0:ℝ) 1 by
      rwa [uIcc_of_le zero_le_one] at hs)) (g := fun v => pulse v ^ 2 / mass)
    (f' := fun s => (J R (chart R s))⁻¹)
    (by
      rw [uIcc_of_le zero_le_one]
      have h : ContinuousOn (chart R) (Icc (0:ℝ) 1) :=
        fun s hs => (chart_rate hr hs).continuousAt.continuousWithinAt
      exact ((J_cont_aux R).comp_continuousOn h).inv₀ (fun s _ => (positive hr _).ne')) hc
  have h₀ := chart_x hr 0
  have h₁ := chart_x hr 1
  rw [(ends hr).1] at h₀
  rw [(ends hr).2] at h₁
  rw [h₀,h₁,intervalIntegral.integral_div,show (∫ v in (0:ℝ)..1, pulse v ^ 2) = mass from rfl,
    div_self mass_pos.ne'] at he
  refine Eq.trans (intervalIntegral.integral_congr ?_) he
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have hp := positive hr (chart R s)
  have hm := mass_pos
  dsimp only [Function.comp_apply]
  rw [localMode,indicator_of_mem hs,envelope,div_pow,sq_sqrt (by positivity)]
  field_simp

def click (b : Bool) : ℝ := if b then 3/4 else 1/4
def response (b y : Bool) := if y then click b else 1-click b

theorem effect {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {a : A}
    (h : Mode a) (b : Bool) :
    reset a b ((1/4:ℂ) • (1:A) + (1/2:ℂ) • (star a*a)) = (click b : ℂ) • (1:A) := by
  have he : ∀ X Y : A, ∀ r t : ℂ,
      reset a b (r • X + t • Y) = r • reset a b X + t • reset a b Y := by
    intro X Y r t
    cases b <;> simp [reset,erase,mul_add,add_mul,smul_add] <;> abel
  rw [he,h.unital,h.bit]
  cases b <;> norm_num [click]
  module

theorem channel : (∀ b y, 0 ≤ response b y) ∧ (∀ b, ∑ y, response b y = 1) := by
  constructor
  · intro b y
    cases b <;> cases y <;> norm_num [response,click]
  · intro b
    simp [response]

def errorRate := error (uniform Bool) response id
def info := information (uniform Bool) response
def advantage := log 2 - binEntropy (1/4)

theorem noise : errorRate = 1/4 := by
  norm_num [errorRate,error,uniform,response,click,Finset.sum_erase_eq_sub]

theorem readout : 0 < advantage ∧ advantage ≤ info := by
  have h : (1/4:ℝ) ≠ 2⁻¹ := by norm_num
  have ht := fano (by simp : 2 ≤ Fintype.card Bool) channel.1 channel.2 id
  change log (Fintype.card Bool) - binEntropy errorRate - errorRate *
    log ((Fintype.card Bool : ℝ)-1) ≤ info at ht
  rw [noise] at ht
  refine ⟨sub_pos.mpr (binEntropy_lt_log_two.mpr h),?_⟩
  norm_num [advantage] at ht ⊢
  exact ht


end
end FromAxioms.LocalReset
