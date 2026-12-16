import Mathlib

/-!
# A compact mode and the sign of its stress integrand

Extend the squared quadratic by zero. Both value and first derivative
vanish at the cuts. Its logarithmic derivative is decreasing inside.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def q (v : ℝ) := max 0 (v*(1-v))
def pulse (v : ℝ) := (q v)^2
def rate (v : ℝ) := 2*q v*(1-2*v)

theorem on_interval {v : ℝ} (h : v ∈ Icc (0:ℝ) 1) : q v = v*(1-v) :=
  max_eq_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))

theorem off_interval {v : ℝ} (h : v ∉ Icc (0:ℝ) 1) : q v = 0 := by
  apply max_eq_left
  rw [mem_Icc,not_and_or] at h
  rcases h with h|h <;> linarith [sq_nonneg v,sq_nonneg (v-1)]

theorem support {v : ℝ} (h : v ∉ Icc (0:ℝ) 1) : pulse v = 0 ∧ rate v = 0 := by
  simp [pulse,rate,off_interval h]

theorem positive_square (x : ℝ) : HasDerivAt (fun t : ℝ => (max 0 t)^2) (2*max 0 x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_left h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with v hv
    simp [max_eq_left (le_of_lt hv)]
  · simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he (t : ℝ) : t⁻¹ • ((max 0 (0+t))^2 - (max 0 (0:ℝ))^2) = max 0 t := by
      by_cases ht : t ≤ 0
      · simp [max_eq_left ht]
      · have hp := lt_of_not_ge ht
        simp [max_eq_right hp.le, sq,hp.ne']
    simp_rw [he]
    simpa using (continuous_const.max continuous_id : Continuous (fun t : ℝ => max 0 t)).continuousWithinAt
      (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  · rw [max_eq_right h.le]
    have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with v hv
    rw [max_eq_right (le_of_lt hv)]

theorem pulse_rate (v : ℝ) : HasDerivAt pulse (rate v) v := by
  have ht : HasDerivAt (fun x => x*(1-x)) (1-2*v) v := by
    apply ((hasDerivAt_id' v).mul ((hasDerivAt_id' v).const_sub 1)).congr_deriv
    ring
  exact (positive_square _).comp v ht

theorem pulse_cont : Continuous pulse := continuous_iff_continuousAt.mpr
  fun v => (pulse_rate v).continuousAt

theorem rate_cont : Continuous rate := by unfold rate q; fun_prop

theorem rate_bound (v : ℝ) : ‖rate v‖ ≤ 2 := by
  by_cases h : v ∈ Icc (0:ℝ) 1
  · rw [rate,on_interval h,Real.norm_eq_abs,abs_mul]
    have ha : 0 ≤ v*(1-v) := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(v*(1-v)))]
    have hb : |1-2*v| ≤ 1 := abs_le.mpr (by constructor <;> linarith [h.1,h.2])
    nlinarith [h.2,sq_nonneg v]
  · simp [(support h).2]

def mass := ∫ v in (0:ℝ)..1, pulse v ^ 2

theorem mass_pos : 0 < mass := by
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (pulse_cont.pow 2).continuousOn
  · exact fun v _ => sq_nonneg _
  · exact ⟨1/2,by norm_num,by norm_num [pulse,q]⟩


def wedge (v w : ℝ) := pulse v * rate w - rate v * pulse w

def quotient (v w : ℝ) := 2*v*(1-v)*w*(1-w)*(v*w + (1-v)*(1-w))

theorem factor {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    wedge v w = (v-w)*quotient v w := by
  rw [wedge,pulse,pulse,rate,rate,on_interval hv,on_interval hw,quotient]
  ring

theorem quotient_bounds {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    quotient v w ∈ Icc (0:ℝ) 2 := by
  have ha := hv.1
  have hb := hw.1
  have hc := sub_nonneg.mpr hv.2
  have hd := sub_nonneg.mpr hw.2
  have he : v*w+(1-v)*(1-w) ≤ 1 := by nlinarith [mul_nonneg ha hd,mul_nonneg hb hc]
  unfold quotient
  constructor
  · positivity
  · apply (mul_le_of_le_one_right (by positivity) he).trans
    apply (mul_le_of_le_one_right (by positivity) (by linarith : 1-w ≤ 1)).trans
    apply (mul_le_of_le_one_right (by positivity) hw.2).trans
    nlinarith [hv.2,sq_nonneg v]

end
end FromAxioms.LocalReset
