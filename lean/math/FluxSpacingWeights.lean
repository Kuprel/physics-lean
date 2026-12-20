import math.FluxSpacingExpansion
import math.FluxSpacingSteps

/-!
# Relative corrections to the weighted far-field signals

At orders four and higher the smaller center displacement does
not affect either coefficient through N⁻². The matrix trace
correction survives the comparison of two successive ratios.
-/
namespace Theory.Giant.Comparison.Harmonics
noncomputable section
set_option autoImplicit false
open Droplet Sea Sea.FiniteRank Filter Topology

def classical (N k q : ℕ) := Flux.far (Flux.giant N k) N q

def relativeCorrection (q : ℕ) := -traceCorrection q / q

variable {K : ℕ → ℕ} {a : ℝ} {q : ℕ}

theorem classical_expansion (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioc (0:ℝ) 1) (u : 4 ≤ q) :
    Expansion (fun N => weight (classical N (K N)) q) (fun N => continuousRef N (K N) q)
      ((1-a)^q) 0 := by
  refine ⟨(ref_limits e q).1,?_⟩
  have t := (displaced u).mul ((e.const_sub 1).pow q)
  rw [zero_mul] at t
  rw [mul_zero]
  apply t.congr'
  filter_upwards [Flux.admissible h e p,eventually_gt_atTop 0] with N hc hn
  rw [weight,classical,Flux.far_power hn (by omega) hc,Flux.circularPower,
    mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),continuousRef,radiusSq]
  ring

theorem ladder_expansion (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 4 ≤ q) :
    Expansion (fun N => numerator N (K N) q) (fun N => discreteRef N (K N) q)
      ((1-a)^q) 0 := by
  refine ⟨(ref_limits e q).2,?_⟩
  have t := (displaced u).mul (scaled_limit e q)
  rw [zero_mul] at t
  rw [mul_zero]
  apply t.congr'
  filter_upwards with N
  rw [numerator,discreteRef]
  ring

theorem hole_expansion (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioc (0:ℝ) 1) (u : 4 ≤ q) :
    Expansion (fun N => weight (Flux.Position.quantized N (K N)) q)
      (fun N => discreteRef N (K N) q) ((1-a)^q) 0 := by
  have b := ladder_expansion e u
  rw [← zero_add (0:ℝ)]
  refine Expansion.trans ⟨b.limit,?_⟩ b
  have t := (nested_rate h p e (by omega : 2 ≤ q) 2).const_mul (q:ℝ)
  rw [mul_zero] at t
  rw [mul_zero]
  apply t.congr'
  filter_upwards with N
  rw [stepPower,weight]
  field_simp

theorem matrix_expansion (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : 0 < a) (u : 4 ≤ q) :
    Expansion (fun N => weight (extremal N (K N)) q)
      (fun N => discreteRef N (K N) q) ((1-a)^q) (relativeCorrection q) := by
  have b := ladder_expansion e u
  rw [← add_zero (relativeCorrection q)]
  refine Expansion.trans ⟨b.limit,?_⟩ b
  have t := (step_second h p e (by omega : 2 ≤ q)).const_mul (q:ℝ)
  rw [show (q:ℝ)*secondTerm q a = (1-a)^q * relativeCorrection q by
    rw [secondTerm,relativeCorrection]; field_simp] at t
  apply t.congr'
  filter_upwards with N
  rw [stepPower,weight]
  field_simp

end
end Theory.Giant.Comparison.Harmonics
