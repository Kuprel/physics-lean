import math.GaussianStringCot
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Free Gaussian string II: the thermal factor of one normal mode

For a normal mode of frequency `ω` observed over Euclidean time `t`, the Dirichlet amplitude
`ω/(2 sinh(tω)) = ω e^{-tω}/(1 - e^{-2tω})` splits into the ground-state factor `e^{-tω}` and the
contribution of the excited states, whose logarithm is `-thermal(tω)` with

  `thermal u = log(1 - e^{-2u})`.

This file collects the one-variable calculus needed for the continuum limit of the thermal term.

* `hasDerivAt_thermal`, `hasDerivAt_thermalD`, `hasDerivAt_flux`: derivatives of `thermal`, of
  its derivative `thermalD u = 2e^{-2u}/(1 - e^{-2u})`, and of `u · thermalD u`, whose derivative
  is `thermalKernel u = thermalD u + u · thermalD' u`.
* `abs_thermalKernel_le`: for `u ≥ u₀ > 0`, `|thermalKernel u| ≤ K(u₀) e^{-u}` with an explicit
  constant `K(u₀)` (`kernelConst`).
* `thermalKernel_neg`: `thermalKernel u < 0` for `u > 0`.
* `mixed_mvt`: the mixed second difference
  `thermal((s+1)a) - thermal(sa) - thermal((s+1)b) + thermal(sb)` equals `thermalKernel u · (a - b)`
  for some `w ∈ (a, b)` and `u ∈ (s w, (s+1) w)` (the mean value theorem twice).

These are elementary facts about one function of one real variable.
-/

namespace Theory.GaussianString
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

/-- Logarithm of the excited-state factor of one normal mode, as a function of `u = t ω`:
`thermal u = log(1 - e^{-2u})`. -/
def thermal (u : ℝ) : ℝ := log (1 - exp (-2 * u))

/-- The derivative of `thermal`: `2 e^{-2u}/(1 - e^{-2u})`. -/
def thermalD (u : ℝ) : ℝ := 2 * exp (-2 * u) / (1 - exp (-2 * u))

/-- The derivative of `thermalD`: `-4 e^{-2u}/(1 - e^{-2u})²`. -/
def thermalDD (u : ℝ) : ℝ := -4 * exp (-2 * u) / (1 - exp (-2 * u)) ^ 2

/-- The derivative of `u ↦ u · thermalD u`. In the continuum limit `d²` times the mixed second
difference of the thermal term of mode `j` tends to `-(π j/R²) · thermalKernel(π j T/R)`. -/
def thermalKernel (u : ℝ) : ℝ := thermalD u + u * thermalDD u

/-- The constant `K(u₀) = 2/δ + 4/δ²`, `δ = 1 - e^{-2u₀}`, of `abs_thermalKernel_le`. -/
def kernelConst (u₀ : ℝ) : ℝ := 2 / (1 - exp (-2 * u₀)) + 4 / (1 - exp (-2 * u₀)) ^ 2

theorem one_sub_exp_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - exp (-2 * u) := by
  have : exp (-2 * u) < 1 := exp_lt_one_iff.mpr (by linarith)
  linarith

theorem kernelConst_nonneg {u₀ : ℝ} (h0 : 0 < u₀) : 0 ≤ kernelConst u₀ := by
  have := one_sub_exp_pos h0
  unfold kernelConst
  positivity

theorem hasDerivAt_exp_neg_two_mul (u : ℝ) :
    HasDerivAt (fun y : ℝ => exp (-2 * y)) (exp (-2 * u) * (-2)) u := by
  have h : HasDerivAt (fun y : ℝ => -2 * y) (-2) u :=
    ((hasDerivAt_id' u).const_mul (-2 : ℝ)).congr_deriv (by ring)
  exact h.exp

theorem hasDerivAt_thermal {u : ℝ} (hu : 0 < u) : HasDerivAt thermal (thermalD u) u := by
  have h := ((hasDerivAt_exp_neg_two_mul u).const_sub 1).log (one_sub_exp_pos hu).ne'
  refine h.congr_deriv ?_
  unfold thermalD
  ring

theorem hasDerivAt_thermalD {u : ℝ} (hu : 0 < u) : HasDerivAt thermalD (thermalDD u) u := by
  have hne := (one_sub_exp_pos hu).ne'
  have h := ((hasDerivAt_exp_neg_two_mul u).const_mul 2).div
    ((hasDerivAt_exp_neg_two_mul u).const_sub 1) hne
  refine h.congr_deriv ?_
  unfold thermalDD
  field

theorem hasDerivAt_flux {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y => y * thermalD y) (thermalKernel u) u := by
  refine ((hasDerivAt_id' u).mul (hasDerivAt_thermalD hu)).congr_deriv ?_
  unfold thermalKernel
  ring

theorem continuousAt_thermalKernel {u : ℝ} (hu : 0 < u) : ContinuousAt thermalKernel u := by
  have hne := (one_sub_exp_pos hu).ne'
  have he : ContinuousAt (fun y : ℝ => exp (-2 * y)) u :=
    (hasDerivAt_exp_neg_two_mul u).continuousAt
  have hDD : ContinuousAt thermalDD u := by
    show ContinuousAt (fun y => -4 * exp (-2 * y) / (1 - exp (-2 * y)) ^ 2) u
    exact (continuousAt_const.mul he).div₀ ((continuousAt_const.sub he).pow 2)
      (pow_ne_zero 2 hne)
  show ContinuousAt (fun y => thermalD y + y * thermalDD y) u
  exact (hasDerivAt_thermalD hu).continuousAt.add (continuousAt_id.mul hDD)

/-- Exponential decay of the kernel: `|thermalKernel u| ≤ K(u₀) e^{-u}` for `0 < u₀ ≤ u`. -/
theorem abs_thermalKernel_le {u₀ u : ℝ} (h0 : 0 < u₀) (hu : u₀ ≤ u) :
    |thermalKernel u| ≤ kernelConst u₀ * exp (-u) := by
  have hu0 : 0 < u := lt_of_lt_of_le h0 hu
  have hδ : 0 < 1 - exp (-2 * u₀) := one_sub_exp_pos h0
  have he0 : 0 < exp (-2 * u) := exp_pos _
  have hδe : 1 - exp (-2 * u₀) ≤ 1 - exp (-2 * u) := by
    have : exp (-2 * u) ≤ exp (-2 * u₀) := exp_le_exp.mpr (by linarith)
    linarith
  have hpos : 0 < 1 - exp (-2 * u) := lt_of_lt_of_le hδ hδe
  have hee : exp (-2 * u) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
  have hue : u * exp (-2 * u) ≤ exp (-u) := by
    have h1 : u ≤ exp u := by linarith [add_one_le_exp u]
    have h2 : exp u * exp (-2 * u) = exp (-u) := by
      rw [← exp_add]
      congr 1
      ring
    calc u * exp (-2 * u) ≤ exp u * exp (-2 * u) := mul_le_mul_of_nonneg_right h1 he0.le
      _ = exp (-u) := h2
  have t1 : 2 * exp (-2 * u) / (1 - exp (-2 * u)) ≤ 2 / (1 - exp (-2 * u₀)) * exp (-u) := by
    calc 2 * exp (-2 * u) / (1 - exp (-2 * u))
        ≤ 2 * exp (-2 * u) / (1 - exp (-2 * u₀)) :=
          div_le_div_of_nonneg_left (by positivity) hδ hδe
      _ = 2 / (1 - exp (-2 * u₀)) * exp (-2 * u) := by ring
      _ ≤ 2 / (1 - exp (-2 * u₀)) * exp (-u) := mul_le_mul_of_nonneg_left hee (by positivity)
  have t2 : u * (4 * exp (-2 * u) / (1 - exp (-2 * u)) ^ 2) ≤
      4 / (1 - exp (-2 * u₀)) ^ 2 * exp (-u) := by
    calc u * (4 * exp (-2 * u) / (1 - exp (-2 * u)) ^ 2)
        = 4 * (u * exp (-2 * u)) / (1 - exp (-2 * u)) ^ 2 := by ring
      _ ≤ 4 * (u * exp (-2 * u)) / (1 - exp (-2 * u₀)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hδ.le hδe 2)
      _ = 4 / (1 - exp (-2 * u₀)) ^ 2 * (u * exp (-2 * u)) := by ring
      _ ≤ 4 / (1 - exp (-2 * u₀)) ^ 2 * exp (-u) := mul_le_mul_of_nonneg_left hue (by positivity)
  have hk : thermalKernel u = 2 * exp (-2 * u) / (1 - exp (-2 * u)) -
      u * (4 * exp (-2 * u) / (1 - exp (-2 * u)) ^ 2) := by
    unfold thermalKernel thermalD thermalDD
    ring
  have p1 : 0 ≤ 2 * exp (-2 * u) / (1 - exp (-2 * u)) := by positivity
  have p2 : 0 ≤ u * (4 * exp (-2 * u) / (1 - exp (-2 * u)) ^ 2) := by positivity
  rw [hk, abs_le]
  unfold kernelConst
  constructor <;> linarith

/-- The kernel is negative: `u ↦ u · thermalD u = 2u/(e^{2u} - 1)` is decreasing. -/
theorem thermalKernel_neg {u : ℝ} (hu : 0 < u) : thermalKernel u < 0 := by
  have hpos := one_sub_exp_pos hu
  have hne := hpos.ne'
  have he0 : 0 < exp (-2 * u) := exp_pos _
  have hlt : 1 - exp (-2 * u) < 2 * u := by
    have := add_one_lt_exp (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hu.ne')
    linarith
  have hk : thermalKernel u =
      2 * exp (-2 * u) * ((1 - exp (-2 * u)) - 2 * u) / (1 - exp (-2 * u)) ^ 2 := by
    unfold thermalKernel thermalD thermalDD
    field
  rw [hk]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : (1 - exp (-2 * u)) - 2 * u < 0 := by linarith
  nlinarith

/-- Mixed second difference of the thermal factor, by the mean value theorem twice. -/
theorem mixed_mvt {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    ∃ w ∈ Ioo a b, ∃ u ∈ Ioo (s * w) ((s + 1) * w),
      thermal ((s + 1) * a) - thermal (s * a) - thermal ((s + 1) * b) + thermal (s * b) =
        thermalKernel u * (a - b) := by
  have hG : ∀ w, 0 < w → HasDerivAt (fun w => thermal ((s + 1) * w) - thermal (s * w))
      ((s + 1) * thermalD ((s + 1) * w) - s * thermalD (s * w)) w := by
    intro w hw
    have h1 := (hasDerivAt_thermal (by positivity : 0 < (s + 1) * w)).comp w
      ((hasDerivAt_id' w).const_mul (s + 1))
    have h2 := (hasDerivAt_thermal (by positivity : 0 < s * w)).comp w
      ((hasDerivAt_id' w).const_mul s)
    refine (h1.sub h2).congr_deriv ?_
    ring
  obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_eq_slope
    (fun w => thermal ((s + 1) * w) - thermal (s * w))
    (fun w => (s + 1) * thermalD ((s + 1) * w) - s * thermalD (s * w)) hab
    (fun x hx => (hG x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hG x (ha.trans hx.1))
  have hw0 : 0 < w := ha.trans hw.1
  have hsw : s * w < (s + 1) * w := by nlinarith
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (fun y => y * thermalD y) thermalKernel hsw
    (fun x hx =>
      (hasDerivAt_flux ((mul_pos hs hw0).trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_flux ((mul_pos hs hw0).trans hx.1))
  refine ⟨w, hw, u, hu, ?_⟩
  have hw'' : (s + 1) * thermalD ((s + 1) * w) - s * thermalD (s * w) =
      (thermal ((s + 1) * b) - thermal (s * b) - (thermal ((s + 1) * a) - thermal (s * a))) /
        (b - a) := hw'
  have hu'' : thermalKernel u =
      ((s + 1) * w * thermalD ((s + 1) * w) - s * w * thermalD (s * w)) /
        ((s + 1) * w - s * w) := hu'
  have e1 : (s + 1) * w - s * w = w := by ring
  rw [e1] at hu''
  have e2 : thermalKernel u = (s + 1) * thermalD ((s + 1) * w) - s * thermalD (s * w) := by
    rw [hu'', div_eq_iff hw0.ne']
    ring
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [e2, hw'', div_mul_eq_mul_div, eq_div_iff hba]
  ring

end
end Theory.GaussianString
