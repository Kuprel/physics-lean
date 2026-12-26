import Mathlib
import math.Irreducible

/-!
# Zero-temperature BCS integral for a constant density of states

The coupling variable w is g times the density of states per spin.
Energy is measured in the same units as the cutoff E.
-/
namespace Theory.Pairing
open Real Set Filter Topology
noncomputable section

def zeroIntegral (E Δ : ℝ) := ∫ ξ in (0:ℝ)..E, (√(ξ^2 + Δ^2))⁻¹

theorem zero_eval (E : ℝ) {Δ : ℝ} (hd : 0 < Δ) :
    zeroIntegral E Δ = Real.arsinh (E/Δ) := by
  have hdif (x : ℝ) : HasDerivAt (fun y => Real.arsinh (y/Δ)) (√(x^2+Δ^2))⁻¹ x := by
    have h := (Real.hasDerivAt_arsinh (x/Δ)).comp x ((hasDerivAt_id' x).div_const Δ)
    have root : √(1+(x/Δ)^2) = √(x^2+Δ^2)/Δ := by
      rw [show 1+(x/Δ)^2 = (x^2+Δ^2)/Δ^2 by field_simp; ring,
        Real.sqrt_div (by positivity),Real.sqrt_sq hd.le]
    rw [root] at h
    convert! h using 1
    field_simp
  have hc : Continuous fun ξ : ℝ => (√(ξ^2+Δ^2))⁻¹ := by
    apply Continuous.inv₀ (by fun_prop)
    intro x
    exact ne_of_gt (by positivity)
  rw [zeroIntegral,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdif x)
    (hc.intervalIntegrable _ _),zero_div,Real.arsinh_zero,sub_zero]

def gap (E w : ℝ) := E / Real.sinh w⁻¹

theorem zero_equation {E Δ w : ℝ} (hd : 0 < Δ) (hw : 0 < w) :
    zeroIntegral E Δ = w⁻¹ ↔ Δ = gap E w := by
  have hs := Real.sinh_pos_iff.mpr (inv_pos.mpr hw)
  rw [zero_eval E hd, gap]
  constructor
  · intro h
    have e := congrArg Real.sinh h
    rw [Real.sinh_arsinh] at e
    rw [eq_div_iff hs.ne']
    rw [div_eq_iff hd.ne'] at e
    exact (mul_comm _ _).trans e.symm
  · intro e
    rw [← Real.arsinh_sinh w⁻¹]
    congr 1
    rw [div_eq_iff hd.ne',mul_comm]
    exact ((eq_div_iff hs.ne').mp e).symm

theorem exact_gap {E w : ℝ} (he : 0 < E) (hw : 0 < w) :
    gap E w / (2*E*exp (-w⁻¹)) = 1 / (1 - exp (-w⁻¹)^2) := by
  have hp := Real.one_lt_exp_iff.mpr (inv_pos.mpr hw)
  have he' := exp_pos w⁻¹
  have hn : 0 < exp w⁻¹ ^ 2 - 1 := by nlinarith
  rw [gap,sinh_eq,Real.exp_neg]
  field_simp

theorem weak {E : ℝ} (he : 0 < E) :
    Tendsto (fun w => gap E w / (2*E*exp (-w⁻¹))) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (h.pow 2)) (by norm_num)
  norm_num only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
    div_one] at hi
  refine hi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (exact_gap he hw).symm

end
end Theory.Pairing
