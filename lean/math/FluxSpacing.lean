import math.FluxProbeComparison

/-!
# A comparison using three successive angular harmonics

Weight the power at order q by q. Form a ratio between consecutive
weights, then difference two such ratios. This statistic discards
an arbitrary common nonzero gain at each rank. Its leading limit
vanishes for either quantum calculation at fixed height.
-/
namespace Theory.Giant.Comparison.Harmonics
noncomputable section
set_option autoImplicit false
open Droplet Sea Filter Topology

def weight (A : ℕ → ℂ) (q : ℕ) := (q:ℝ) * ‖A q‖^2

def ratio (P : ℕ → ℝ) (q : ℕ) := P (q+1) / P q

def gap (P : ℕ → ℝ) (q : ℕ) := ratio P (q+1) - ratio P q

def spacing (A : ℕ → ℂ) (q : ℕ) := gap (weight A) q

def fixed (a Y : ℝ) (q : ℕ) :=
  (1-a)^q * (Y^2 / (1-a + Y^2))^(2*(q+2))

variable {q : ℕ} {a Y : ℝ} {K : ℕ → ℕ}

theorem gain (A : ℕ → ℂ) (q : ℕ) {c : ℂ} (h : c ≠ 0) :
    spacing (fun j => c * A j) q = spacing A q := by
  have w (j : ℕ) : weight (fun k => c * A k) j = ‖c‖^2 * weight A j := by
    rw [weight,weight,norm_mul,mul_pow,mul_left_comm]
  have e (j : ℕ) : ratio (weight (fun k => c * A k)) j = ratio (weight A) j := by
    rw [ratio,w,w,mul_div_mul_left _ _ (by positivity),ratio]
  rw [spacing,spacing,gap,gap,e,e]

theorem weighted (u : 2 ≤ q) (a Y : ℝ) : q * intensity q a Y = fixed a Y q := by
  have p : (q:ℝ) ≠ 0 := by positivity
  rw [intensity,← mul_assoc,mul_div_cancel₀ _ p,fixed]

theorem fixed_pos (h : a < 1) (hy : 0 < Y) (q : ℕ) : 0 < fixed a Y q := by
  have e := sub_pos.mpr h
  unfold fixed
  positivity

theorem fixed_ratio (h : a < 1) (hy : 0 < Y) (q : ℕ) :
    ratio (fixed a Y) q = (1-a) * (Y^2/(1-a+Y^2))^2 := by
  rw [ratio,div_eq_iff (fixed_pos h hy q).ne',fixed,fixed,
    show 2*(q+1+2) = 2*(q+2)+2 by omega,pow_add,pow_succ]
  ring

theorem fixed_gap (h : a < 1) (hy : 0 < Y) (q : ℕ) : gap (fixed a Y) q = 0 := by
  rw [gap,fixed_ratio h hy,fixed_ratio h hy,sub_self]

theorem gaps {P : ℕ → ℕ → ℝ} {V : ℕ → ℝ}
    (e : ∀ j ≥ q, Tendsto (fun N => P N j) atTop (𝓝 (V j)))
    (p : ∀ j ≥ q, V j ≠ 0) :
    Tendsto (fun N => gap (P N) q) atTop (𝓝 (gap V q)) := by
  have d (j : ℕ) (h : q ≤ j) :
      Tendsto (fun N => ratio (P N) j) atTop (𝓝 (ratio V j)) :=
    (e _ (by omega : q ≤ j+1)).div (e j h) (p j h)
  exact (d (q+1) (by omega)).sub (d q le_rfl)

theorem fixed_spacing (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => spacing (fun j => matrixScan N (K N) j Y) q) atTop (𝓝 0) ∧
    Tendsto (fun N => spacing (fun j => Flux.Position.probe N (K N) j Y) q) atTop (𝓝 0) := by
  rw [← fixed_gap ha.2 hy q]
  constructor
  · apply gaps _ (fun j _ => (fixed_pos ha.2 hy j).ne')
    intro j hj
    rw [← weighted (u.trans hj)]
    exact (quantum_power h e ⟨ha.1,ha.2.le⟩ (u.trans hj) hy).1.const_mul _
  apply gaps _ (fun j _ => (fixed_pos ha.2 hy j).ne')
  intro j hj
  rw [← weighted (u.trans hj)]
  exact (quantum_power h e ⟨ha.1,ha.2.le⟩ (u.trans hj) hy).2.const_mul _

end
end Theory.Giant.Comparison.Harmonics
