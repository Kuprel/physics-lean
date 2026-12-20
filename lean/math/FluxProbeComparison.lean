import math.FluxProbeLimit
import math.FluxQuantizedTest
import math.FluxCalibrated

/-!
# Matching the fixed-height quantum readings

On one side take a weighted matrix trace between two normalized
centered minors. On the other take a normalized matrix element of a
bulk scalar derivative between two geometric charge eigenfunctions.
The signed limit uses the monomial phase convention. The power limit
allows independent phase and metric choices at every rank.
-/
namespace Theory.Giant.Comparison
noncomputable section
set_option autoImplicit false
open Droplet Sea Filter Topology
open Theory.Droplet.Flux.Position

variable {K : ℕ → ℕ} {a Y Z : ℝ} {q : ℕ}

theorem quantum_limit (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => probe N (K N) q Y) atTop (𝓝 (heightProfile q a Y)) :=
  probe_limit (sub_nonneg.mpr ha.2) (sub_lt_self _ ha.1)
    (FiniteRank.deficit_limit h e) h
    ((growing_charge e ha.1).eventually (eventually_ge_atTop q)) u hy

theorem quantum_match (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => matrixScan N (K N) q Y - probe N (K N) q Y) atTop (𝓝 0) := by
  simpa only [sub_self] using (matrix_limit h e ha u hy).sub (quantum_limit h e ha u hy)

theorem quantum_power (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => ‖matrixScan N (K N) q Y‖^2) atTop (𝓝 (intensity q a Y)) ∧
    Tendsto (fun N => ‖probe N (K N) q Y‖^2) atTop (𝓝 (intensity q a Y)) := by
  rw [← power_value ha.2 q hy]
  exact ⟨(matrix_limit h e ha u hy).norm.pow _,(quantum_limit h e ha u hy).norm.pow _⟩

theorem arbitrary_states (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y)
    {B : ℕ → ℝ → ℝ} {g f : ℕ → ℂ → ℂ} (b : ∀ᶠ N in atTop,
      Flux.Position.Regular N (B N) ∧ Eigen N (K N-q) (g N) ∧ Eigen N (K N) (f N) ∧
      ¬ Set.EqOn (g N) 0 (domain N) ∧ ¬ Set.EqOn (f N) 0 (domain N)) :
    Tendsto (fun N => ‖amplitude N (B N) (g N) (f N) (detector N q Y)‖^2)
      atTop (𝓝 (intensity q a Y)) := by
  apply (quantum_power h e ha u hy).2.congr'
  filter_upwards [eventually_gt_atTop 0,h,b] with N hn hk hb
  obtain ⟨v,p,s,x,y⟩ := hb
  exact (v.power hn hk p s x y _).symm

theorem quantum_ratios (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) (hz : 0 < Z) :
    Tendsto (fun N => matrixRatio N (K N) q Y Z -
      ‖probe N (K N) q Y‖ / ‖probe N (K N) q Z‖) atTop (𝓝 0) := by
  have b : a ∈ Set.Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have p := norm_ne_zero_iff.mpr (same_units ha u hz).2.1
  have m := (matrix_limit h e b u hy).norm.div (matrix_limit h e b u hz).norm p
  have r := (quantum_limit h e b u hy).norm.div (quantum_limit h e b u hz).norm p
  simpa only [sub_self,Pi.div_apply,matrixRatio] using m.sub r

end
end Theory.Giant.Comparison
