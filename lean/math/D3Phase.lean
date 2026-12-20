import math.D3Bound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The symplectic cylinder and its two projective charts

The endpoint coefficient is angular momentum. In the chart whose
squared modulus is u, use r² = u/(1+u). The derivative of the
moment map gives the density in du dψ, in the orientation with
increasing charge. Inverting the radius and reversing ψ gives the
chart at the other pole.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Set

def fraction (u : ℝ) := u/(1+u)
def height (N u : ℝ) := N * fraction u
def curvature (N u : ℝ) := N / (1+u)^2
def kahler (N u : ℝ) := N * log (1+u)

theorem fraction_range {u : ℝ} (h : 0 < u) : fraction u ∈ Ioo (0:ℝ) 1 := by
  unfold fraction
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem interior {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    0 < x/(1-x) ∧ fraction (x/(1-x)) = x := by
  have e := sub_pos.mpr h.2
  have p := h.1
  refine ⟨by positivity,?_⟩
  rw [fraction,div_eq_iff (by positivity)]
  field_simp
  ring

theorem orbit_charge (N : ℝ) {u : ℝ} (h : 0 < u) :
    momentum N √(fraction u) 0 1 = height N u := by
  have a := (fraction_range h).1
  rw [(rotating N (sqrt_pos.mpr a)).2.2,sq_sqrt a.le,height]

theorem metric_connection (N : ℝ) {u : ℝ} (h : 0 ≤ u) :
    u * deriv (kahler N) u = height N u := by
  have e : HasDerivAt (kahler N) (N * (1/(1+u))) u :=
    ((((hasDerivAt_id' u).const_add 1).log (by dsimp; positivity)).const_mul N)
  rw [e.deriv,height,fraction]
  ring

theorem symplectic (N : ℝ) {u : ℝ} (h : 0 ≤ u) :
    HasDerivAt (height N) (curvature N u) u := by
  apply (((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 1)
    (by dsimp; positivity)).const_mul N).congr_deriv
  unfold curvature
  ring

theorem overlap (N : ℝ) {u : ℝ} (h : 0 < u) :
    height N u + height N u⁻¹ = N ∧ curvature N u⁻¹ / u^2 = curvature N u := by
  unfold height fraction curvature
  constructor <;> field_simp <;> ring

theorem high_limit (N : ℝ) : Tendsto (height N) atTop (𝓝 N) := by
  have e : Tendsto (fun u : ℝ => N/(1+u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  apply Tendsto.congr' _ (show Tendsto (fun u : ℝ => N-N/(1+u)) atTop (𝓝 N) from by
    simpa using! (tendsto_const_nhds (x := N)).sub e)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u h
  unfold height fraction
  field_simp
  ring

theorem phase_area {N : ℝ} (h : 0 ≤ N) :
    (∫ _ψ in (0:ℝ)..2*π, ∫ u in Ioi (0:ℝ), curvature N u) = 2*π*N := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u hu => symplectic N (u := u) hu)
    (fun u _ => by unfold curvature; positivity) (high_limit N)]
  simp [height,fraction]

end
end Theory.Giant
