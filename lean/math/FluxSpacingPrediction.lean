import math.FluxSpacingWeights

/-!
# A gain-independent finite-rank prediction

At orders q, q+1 and q+2 with q ≥ 4, compare differences of
successive ratios of weighted powers. The first signal is common
to the two quantum systems. The next distinguishes them.
-/
namespace Theory.Giant.Comparison.Harmonics
noncomputable section
set_option autoImplicit false
open Droplet Sea Sea.FiniteRank Filter Topology

def second (q : ℕ) (a : ℝ) := 1 + (1-a)*(2 - (q:ℝ)*(q+1)/2)

variable {K : ℕ → ℕ} {a : ℝ} {q : ℕ}

theorem relative_eq (u : 4 ≤ q) :
    relativeCorrection q = -(q:ℝ)*(q-1)*(q+1)*(q-2)/24 + q*(q-1) := by
  rw [relativeCorrection,traceCorrection,ite_eq_right (by omega),genusOne]
  field_simp
  ring

theorem curvature (u : 4 ≤ q) :
    relativeCorrection (q+2) - 2*relativeCorrection (q+1) + relativeCorrection q =
      2 - (q:ℝ)*(q+1)/2 := by
  rw [relative_eq (show 4 ≤ q+2 by omega),relative_eq (show 4 ≤ q+1 by omega),relative_eq u]
  push_cast
  ring

theorem classical_spacing (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioo (0:ℝ) 1) (u : 4 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * spacing (classical N (K N)) q) atTop (𝓝 0) := by
  have t := gap_error (M := fun N => weight (classical N (K N)))
    (R := fun N => continuousRef N (K N)) (C := fun _ => 0) (q := q)
    (sub_pos.mpr p.2) (fun _ d => classical_expansion h e ⟨p.1,p.2.le⟩ (u.trans d))
  simp only [mul_zero,sub_zero,add_zero] at t
  apply t.congr'
  filter_upwards [continuous_gap e p.2 q] with N b
  rw [b,sub_zero,spacing]

theorem shift_spacing {G : ℕ → ℝ} {c : ℝ}
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (p : a < 1)
    (t : Tendsto (fun N : ℕ => (N:ℝ)^2 * (G N - gap (discreteRef N (K N)) q))
      atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (G N - Flux.cell N)) atTop (𝓝 (1+c)) := by
  apply (t.const_add 1).congr'
  filter_upwards [eventually_gt_atTop 0,discrete_gap e p q] with N hn b
  rw [b,Flux.cell]
  field_simp
  ring

theorem hole_spacing (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioo (0:ℝ) 1) (u : 4 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (spacing (Flux.Position.quantized N (K N)) q -
      Flux.cell N)) atTop (𝓝 1) := by
  have t := gap_error (M := fun N => weight (Flux.Position.quantized N (K N)))
    (R := fun N => discreteRef N (K N)) (C := fun _ => 0) (q := q)
    (sub_pos.mpr p.2) (fun _ d => hole_expansion h e ⟨p.1,p.2.le⟩ (u.trans d))
  simpa only [mul_zero,sub_zero,add_zero,spacing] using shift_spacing e p.2 t

theorem matrix_spacing (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (p : a ∈ Set.Ioo (0:ℝ) 1) (u : 4 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (spacing (extremal N (K N)) q -
      Flux.cell N)) atTop (𝓝 (second q a)) := by
  have t := gap_error (M := fun N => weight (extremal N (K N)))
    (R := fun N => discreteRef N (K N)) (C := relativeCorrection) (q := q)
    (sub_pos.mpr p.2) (fun _ d => matrix_expansion h e p.1 (u.trans d))
  rw [curvature u] at t
  exact shift_spacing e p.2 t

theorem leading {G : ℕ → ℝ} {c : ℝ}
    (t : Tendsto (fun N : ℕ => (N:ℝ)^2 * (G N - Flux.cell N)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (N:ℝ) * G N) atTop (𝓝 1) := by
  have b := (t.mul Flux.cell_zero).const_add 1
  rw [mul_zero,add_zero] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Flux.cell]
  field_simp
  ring

end
end Theory.Giant.Comparison.Harmonics
