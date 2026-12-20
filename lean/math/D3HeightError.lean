import math.D3HeightGain
import math.D3ScanControl

/-!
# Uniform control of the projection error at fixed chart height
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

def scanError (N q : ℕ) (Y : ℝ) :=
  (detectorError q Y / N) / Real.sqrt (lightWeight N q / (N:ℝ)^q)

variable {N k q : ℕ} {Y : ℝ}

theorem scaled_error (u : 2 ≤ q) (hn : 0 < N) (Y : ℝ) :
    detectorError q (height N Y) / Real.sqrt (lightWeight N q) = scanError N q Y := by
  have a : 0 ≤ lightWeight N q := by
    let : NeZero N := ⟨hn.ne'⟩
    rw [← light_norm]; positivity
  have b : (N:ℝ) ≠ 0 := by positivity
  have p : (Real.sqrt N)^q = (Real.sqrt N)^(q-2) * N := by
    conv_lhs => rw [← Nat.sub_add_cancel u,pow_add]
    rw [Real.sq_sqrt (by positivity)]
  have t : Real.sqrt ((N:ℝ)^q) = (Real.sqrt N)^q := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt N)^q),← pow_mul,
      Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [scanError,Real.sqrt_div a,t,p,
    div_div_eq_mul_div,detectorError,detectorError,height,mul_pow]
  field_simp

theorem scan_error (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) (hy : 0 < Y) :
    ‖scan N k q (height N Y) - prediction N k q (height N Y)‖ ≤ scanError N q Y := by
  have hn : 0 < N := by omega
  rw [← scaled_error u hn]
  exact scan_control h d u (height_pos hn hy)

theorem scanError_limit (u : 2 ≤ q) (Y : ℝ) :
    Tendsto (fun N => scanError N q Y) atTop (𝓝 0) := by
  have a : Tendsto (fun N : ℕ => detectorError q Y / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [zero_div,scanError] using! a.div (light_limit u).sqrt
    (show Real.sqrt q ≠ 0 by positivity)

theorem error_limit {K : ℕ → ℕ} (h : ∀ᶠ N in atTop, K N ≤ N)
    (v : ∀ᶠ N in atTop, q ≤ K N) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => scan N (K N) q (height N Y) - prediction N (K N) q (height N Y))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (scanError_limit u Y)
  filter_upwards [h,v] with N a b
  exact scan_error a b u hy

end
end Theory.Giant.Sea
