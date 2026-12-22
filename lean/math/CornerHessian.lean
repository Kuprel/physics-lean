import math.CornerTaylor
import math.CornerMixing

/-!
# The second variation of a smooth invariant level

Each ray sees the corresponding coefficient of the Hessian. Invariance
under the rotation forces those coefficients to be independent of
direction on the unit circle.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open Filter Topology Set

variable {f : ℂ → ℝ} {H : Hessian}

theorem quadratic_scale (H : Hessian) (t : ℝ) (z : ℂ) :
    quadratic H (t • z) = t^2 * quadratic H z := by
  simp only [quadratic,map_smul,smul_apply,smul_eq_mul]
  ring

theorem approach (z : ℂ) : Tendsto (fun t : ℝ => t • z) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_smul,id_eq] using!
    ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x)
      (𝓝[>] 0) (𝓝 0)).smul_const z)

theorem Second.ray (d : Second f H) (z : ℂ) :
    Tendsto (fun t : ℝ => (f (t • z) - f 0 - t*fderiv ℝ f 0 z)/t^2)
      (𝓝[>] 0) (𝓝 (quadratic H z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε b
  let q := ε/(‖z‖^2+1)
  have a : 0 < q := by unfold q; positivity
  have c : q*‖z‖^2 < ε := by
    have e : q*(‖z‖^2+1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith only [e,a]
  filter_upwards [self_mem_nhdsWithin,(approach z).eventually (d.taylor a)] with t p h
  have k : 0 < t := p
  rw [quadratic_scale,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos k,mul_pow] at h
  rw [Real.dist_eq,div_sub' (show t^2 ≠ 0 by positivity),abs_div,abs_of_pos (pow_pos k 2),
    div_lt_iff₀ (by positivity)]
  apply h.trans_lt
  convert mul_lt_mul_of_pos_right c (pow_pos k 2) using 1
  ring

theorem Second.zero_gradient (d : Second f H)
    (a : ∀ᶠ z in 𝓝 (0:ℂ), f (rotate z) = f z) :
    fderiv ℝ f 0 = 0 :=
  stationary (d.first.self_of_nhds.hasFDerivAt) a

theorem Second.round (d : Second f H)
    (a : ∀ᶠ z in 𝓝 (0:ℂ), f (rotate z) = f z) (z : ℂ) :
    quadratic H z = radial H * ‖z‖^2 := by
  apply invariant_quadratic H _ z
  intro y
  refine tendsto_nhds_unique (d.ray (rotate y)) ((d.ray y).congr' ?_)
  filter_upwards [(approach y).eventually a] with t h
  have r : t • rotate y = rotate (t • y) := by rw [rotate,rotate,mul_smul_comm]
  rw [r,h,d.zero_gradient a]
  simp

end
end Theory.SelfDualCorner
