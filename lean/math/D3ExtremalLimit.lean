import math.D3Strength
import math.D3LightScaling

/-!
# The extremal coefficient at finite charge density

For a fixed light trace and a sequence of large columns, the two
projection weights cancel asymptotically. The sign comes from
sorting the hole in the alternating determinant.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {k : ℕ → ℕ} {a : ℝ} {q : ℕ}

theorem strength_limit (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (d : 2 ≤ q) :
    Tendsto (fun N => strength N (k N) q) atTop (𝓝 ((1-a)^q / q)) := by
  have r := (scaled_ladder h e q).div (light_limit d) (by positivity)
  have w := (((dressing_limit d).pow 2).mul r).mul (relative_weight h g e q)
  rw [one_pow,one_mul,mul_one] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [strength,Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (N:ℝ)^q ≠ 0)]

theorem extremal_limit (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (d : 2 ≤ q) :
    Tendsto (fun N => extremal N (k N) q) atTop
      (𝓝 (-(-1:ℂ)^q * (Real.sqrt ((1-a)^q / q):ℂ))) := by
  have w := (Complex.continuous_ofReal.tendsto _).comp (strength_limit h g e d).sqrt
  apply (w.const_mul (-(-1:ℂ)^q)).congr'
  filter_upwards [h,g.eventually (eventually_ge_atTop q)] with N hn u
  exact (normalized_three_point hn u d).symm

theorem maximal_emission (d : 2 ≤ q) :
    Tendsto (fun N => extremal N N q) atTop (𝓝 0) := by
  have e : Tendsto (fun N : ℕ => (N:ℝ)/N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (div_self (by positivity : (N:ℝ) ≠ 0)).symm
  simpa [zero_pow (by omega : q ≠ 0)] using
    extremal_limit (k := fun N => N) (.of_forall fun _ => le_rfl) tendsto_id e d

end
end Theory.Giant.Sea
