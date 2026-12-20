import math.DropletCellComparison
import math.FluxSpacingPrediction

/-!
# Higher harmonics after calibrating with the occupied trace

Compute the change of spacing using the centered norm and the
cutoff. The calculation does not use the limiting matrix spacing
or a transition measurement from the matrix system.
-/
namespace Theory.Giant.Comparison.Harmonics
noncomputable section
set_option autoImplicit false
open Droplet Sea Sea.FiniteRank Filter Topology

variable {K : ℕ → ℕ} {a : ℝ} {q : ℕ}

theorem cell_expansion (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioc (0:ℝ) 1) (u : 4 ≤ q) :
    Expansion (fun N => weight (Cell.reading N (K N)) q)
      (fun N => discreteRef N (K N) q) ((1-a)^q) (relativeCorrection q) := by
  have b := ladder_expansion e u
  rw [← add_zero (relativeCorrection q)]
  refine Expansion.trans ⟨b.limit,?_⟩ b
  have v : 2 ≤ q := by omega
  have t := ((cell_cutoff h p e v 2).const_mul (q:ℝ)).add
    ((trace_power_limit e v).neg.mul (trace_limit v))
  rw [mul_zero,zero_add,show -((1-a)^q/q) * traceCorrection q =
    (1-a)^q * relativeCorrection q by rw [relativeCorrection]; ring] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop q] with N hn
  rw [weight,show numerator N (K N) q = q * stepPower N (K N) q by
    rw [stepPower,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]]
  linear_combination (norm := (field_simp; ring)) -((N:ℝ)^2 * q) * light_shift v hn (K N)

theorem cell_spacing (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioo (0:ℝ) 1) (u : 4 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (spacing (Cell.reading N (K N)) q -
      Flux.cell N)) atTop (𝓝 (second q a)) := by
  have t := gap_error (M := fun N => weight (Cell.reading N (K N)))
    (R := fun N => discreteRef N (K N)) (C := relativeCorrection) (q := q)
    (sub_pos.mpr p.2) (fun _ d => cell_expansion h e ⟨p.1,p.2.le⟩ (u.trans d))
  rw [curvature u] at t
  exact shift_spacing e p.2 t

end
end Theory.Giant.Comparison.Harmonics
