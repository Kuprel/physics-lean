import math.LoopTimeScale
import math.LoopPotential

/-!
# Spatial changes near a fixed radius

A derivative of the static potential and convexity of the physical
logarithm determine the change across a thin spatial interval.
Its width times the time length stays bounded away from zero for
every fixed nonzero displacement.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

variable {G : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {R : ℕ} {F : ℝ}

def difference (G : ℝ → ℝ → ℝ) (R T : ℕ) (a b : ℝ) :=
  offset G R T (stretch T) a b - G R (shifted b T)

theorem spatial_limit (p : Potential G V) (d : ConvexRows G)
    (r : 0 < R) (g : HasDerivAt V F R) (a b : ℝ) (k : |b| ≤ 6) :
    Tendsto (fun T => difference G R T a b) atTop (𝓝 (-F*a*(12+b))) := by
  by_cases z : a = 0
  · simp only [z,difference,shifted,offset,zero_div,add_zero,sub_self,mul_zero,zero_mul]
    exact tendsto_const_nhds
  have j : ∀ᶠ T in atTop, (R:ℝ)+a/stretch T ≠ R := by
    filter_upwards [stretch_large.eventually (eventually_gt_atTop 0)] with T h
    exact fun e => (div_ne_zero z (by positivity : (stretch T:ℝ) ≠ 0))
      (add_left_cancel (e.trans (add_zero _).symm))
  have v := p.moving d (by positivity) g (shifted_large k) (narrow R a) j
  refine ((v.mul_const a).mul (shifted_scale b)).congr' ?_
  filter_upwards [stretch_large.eventually (eventually_gt_atTop 0),
    (shifted_large k).eventually (eventually_gt_atTop 0)] with T h w
  rw [slope_def_field]
  change (_-_)/(_-_)*a*(shifted b T/stretch T) =
    G ((R:ℝ)+a/stretch T) (shifted b T) - G R (shifted b T)
  rw [add_sub_cancel_left]
  field_simp

theorem cross_limit (p : Potential G V) (d : ConvexRows G)
    (r : 0 < R) (g : HasDerivAt V F R) (v : ℝ) (k : |v| ≤ 6) :
    Tendsto (fun T => signedCross (offset G R T (stretch T)) v) atTop (𝓝 ((2*v)^2*F)) := by
  have h : |-v| ≤ 6 := by rwa [abs_neg]
  have f := spatial_limit p d r g
  have e := (((f v _ h).add (f (-v) _ k)).sub (f (-v) _ h)).sub (f v _ k)
  convert e using 1
  · ext T
    unfold signedCross difference
    ring
  congr 1
  ring

end
end Theory.LoopBounds
