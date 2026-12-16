import FromAxioms.ReplicaCutoff
import FromAxioms.ThermalInterval

/-!
# Regulator dependence of the interval replica formula

The pure universal factor cannot simultaneously be all positive integer
power sums of one positive trace-class operator at fixed cutoff.
Retain the logarithm of the normalization factor and the cutoff error.
Their slopes at replica order one give the entropy correction. A common
normalization cancels in interval differences.
-/
namespace FromAxioms.ReplicaCutoff
open ThermalInterval Real Filter Topology
noncomputable section
variable {ι : Type*} {c β ℓ ε : ℝ}

theorem no_trace (hc : 0 < c) (he : 0 < ε) (hcut : ε < span β ℓ)
    (ρ : ι → ℝ) (hp : ∀ i, 0 ≤ ρ i)
    (exactTrace : ∀ n : ℕ, HasSum (fun i => ρ i^(n+1)) (exp (logMoment c β ℓ ε (n+1)))) :
    False := by
  have ha := mul_pos (div_pos hc (by norm_num : (0:ℝ)<6))
    (Real.log_pos ((one_lt_div he).mpr hcut))
  refine obstruction ha ρ hp fun n => ?_
  rw [show -(c/6 * log (span β ℓ / ε)) * ((n:ℝ)+1 - 1/(n+1)) =
    logMoment c β ℓ ε (n+1) by unfold logMoment; ring]
  exact exactTrace n

theorem slope {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 1) (h1 : f 1 = 0) :
    Tendsto (fun n => f n / (1-n)) (𝓝[≠] 1) (𝓝 (-d)) := by
  refine h.tendsto_slope.neg.congr fun n => ?_
  rw [slope_def_field,h1,sub_zero,← div_neg,neg_sub]

theorem normalized (c β ℓ ε : ℝ) {logZ offset err : ℝ → ℝ} {d e : ℝ}
    (law : ∀ᶠ n in 𝓝[>] 1, logZ n = logMoment c β ℓ ε n + offset n + err n)
    (hd : HasDerivAt offset d 1) (hz : offset 1 = 0)
    (he : HasDerivAt err e 1) (he0 : err 1 = 0) :
    Tendsto (fun n => logZ n / (1-n)) (𝓝[>] 1) (𝓝 (entropy c β ℓ ε - d - e)) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  refine ((((replica c β ℓ ε).add (slope hd hz)).add (slope he he0)).mono_left
    (nhdsGT_le_nhdsNE 1)).congr' ?_
  filter_upwards [law] with n h
  rw [h,add_div,add_div]

theorem differences (c β ℓ r ε : ℝ) {left right offset : ℝ → ℝ}
    (hl : ∀ᶠ n in 𝓝[>] 1, left n = logMoment c β ℓ ε n + offset n)
    (hr : ∀ᶠ n in 𝓝[>] 1, right n = logMoment c β r ε n + offset n) :
    Tendsto (fun n => (left n - right n)/(1-n)) (𝓝[>] 1)
      (𝓝 (entropy c β ℓ ε - entropy c β r ε)) := by
  refine (((replica c β ℓ ε).sub (replica c β r ε)).mono_left (nhdsGT_le_nhdsNE 1)).congr' ?_
  filter_upwards [hl,hr] with n h k
  rw [h,k,add_sub_add_right_eq_sub,sub_div]

theorem scaling (c β ℓ d : ℝ) {S error : ℝ → ℝ}
    (law : ∀ᶠ ε in 𝓝[>] 0, S ε = entropy c β ℓ ε - d - error ε)
    (small : Tendsto error (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => S ε - entropy c β ℓ ε) (𝓝[>] 0) (𝓝 (-d)) := by
  have e := (tendsto_const_nhds (x:=-d)).sub small
  rw [sub_zero] at e
  refine e.congr' ?_
  filter_upwards [law] with ε h
  rw [h]
  ring
end
end FromAxioms.ReplicaCutoff
