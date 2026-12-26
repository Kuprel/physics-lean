import math.MassReader

/-!
# Compact energy averages from the trace asymptotic

Only the short-distance coefficient and positivity are used. After
normalization, the limiting energy average has density proportional
to y^7 exp(−y). Monomials of the damped energy give the data at
positive integer multiples of the original separation.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Real Topology

def scale (t : ℝ) := t^8*(log t⁻¹)^2
def short (F : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun t => scale t * F t) (𝓝[>] 0) (𝓝 a)

def reference (a : ℝ) : Reading :=
  fun f => a/5040 * sample (volume.restrict (Ioi 0))
    (fun y => y^7*exp (-y)) (damp 1) f

variable {a k : ℝ} {F : ℝ → ℝ} {μ : Measure ℝ}

theorem short.dilate (h : short F a) (p : 0 < k) :
    Tendsto (fun t => scale t * F (k*t)) (𝓝[>] 0) (𝓝 (a*(1/k)^8)) := by
  have j : Tendsto (fun t => k*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero p).ge
  have l : Tendsto (fun t => log (k*t)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp j)
  have r : Tendsto (fun t => 1 + log k/log (k*t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := log k)).div_atTop l)
  have c := ((h.comp j).mul_const ((1/k)^8)).mul (r.pow 2)
  rw [one_pow,mul_one] at c
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin,l.eventually (eventually_gt_atTop 0)] with t v w
  have t₀ : 0 < t := v
  have w₀ : 0 < log (k*t)⁻¹ := w
  have e : log t⁻¹ = log (k*t)⁻¹ + log k := by
    rw [log_inv,log_inv,log_mul p.ne' t₀.ne']; ring
  simp only [Function.comp_apply,scale]
  rw [e]
  generalize log (k*t)⁻¹ = L at w₀ ⊢
  field_simp

theorem reference_pos (p : 0 < a) : Positive (reference a) := by
  have v : IntegrableOn (fun y : ℝ => y^7 * exp (-y)) (Ioi 0) := by
    have k := integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1:ℝ) < (7:ℕ))
      (by norm_num : (0:ℝ) < 1)
    simpa only [Real.rpow_natCast,Real.rpow_one] using k
  apply Positive.scale _ (by positivity)
  apply positive_sample v _ (by unfold damp; fun_prop) (damp_mem le_rfl one_pos)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y h
  have q : 0 < y := h
  positivity

theorem reference_power (a : ℝ) (n : ℕ) :
    reference a (fun z => z^n) = a*(1/(n+1:ℝ))^8 := by
  have eq (y : ℝ) :
      y^7*exp (-y)*damp 1 y^n = y^7*exp (-((n+1:ℝ)*y)) := by
    rw [damp,mul_assoc,← Real.exp_natCast_mul,← exp_add]
    congr 2
    ring
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by norm_num : (0:ℝ) < (7:ℕ)+1) (by positivity : 0 < (n+1:ℝ))
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one 7] at e
  simp only [Real.rpow_natCast] at e
  simp only [reference,sample,eq]
  rw [e]
  norm_num [Nat.factorial]
  ring

theorem energy_limit (r : Law F μ) (p : 0 < a) (h : short F a)
    {g : ℝ → ℝ} (c : Continuous g) :
    Tendsto (fun t => scale t * averaged μ t g) (𝓝[>] 0) (𝓝 (reference a g)) := by
  refine transfer (A := fun t g => scale t * averaged μ t g) ?_ (reference_pos p) ?_ c
  · filter_upwards [self_mem_nhdsWithin] with t q
    exact (r.positive q).scale (by unfold scale; positivity)
  intro n
  rw [reference_power]
  refine (h.dilate (by positivity : 0 < (n+1:ℝ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t q
  rw [r.moment q n]

end
end Theory.MassUV
