import math.EventFiniteForecast
import math.EventAxisEnvelope

/-!
# Two gaps can approximate a supporting line arbitrarily closely

Fix the first gap and move only the second one later. The upper
and lower squared rates converge to the same value. The formulas
consume exactly four probabilities at a station.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology

abbrev Mark := Normal.PairRead × Normal.PairRead

def sample (p : Pairs) (j : ℕ) : Mark := (p 0, p j)

def compute (a : Mark) (j : ℕ) : Bounds :=
  let z := 1/Normal.strength a.1
  let x := Normal.phase a.1/(2*π)
  let y := Normal.phase a.2/(2*π)
  let v := ((1-y)/y)^2
  ⟨z,z,v-((1-2*x)^2/(4*x^4)+1)/(j:ℝ)^2,v⟩

def measured (p : Pairs) (j : ℕ) := compute (sample p j) j

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

theorem reduced (h : Recorded p U F 0) (j : ℕ) :
    measured p j = ⟨G.label F.x,G.label F.x,upper p j ^ 2 -
      (allowance p+1)/(j:ℝ)^2,upper p j ^ 2⟩ := by
  rw [G.label_eq F.above.le,← h.tag]
  rfl

theorem tight (h : Recorded p U F 0) {j : ℕ} (e : 0 < j)
    (u : 1 ≤ (measured p j).bottom) : (measured p j).fits F := by
  refine ⟨?_,?_,u⟩
  · rw [reduced h]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨l,r⟩ := h.interval e
  rw [reduced h]
  exact ⟨lt_of_lt_of_le (sub_lt_sub_left (div_lt_div_of_pos_right
    (lt_add_one (allowance p)) (by positivity : 0 < (j:ℝ)^2)) _) l,r⟩

theorem top_limit (h : Recorded p U F 0) :
    Tendsto (fun j => (measured p j).top) atTop (𝓝 (power F)) := by
  have t : Tendsto (portion p) atTop (𝓝 (AxisSurvey.rate F)) := by
    have x := h.turn_limit.div_const (2*π)
    rwa [mul_div_cancel_right₀ _ (by positivity : 2*π ≠ 0)] at x
  have k : (1-AxisSurvey.rate F)/AxisSurvey.rate F = spinRatio F := by
    have v := F.omega_pos
    have w := sqrt_pos.mpr (G.rising _ G.hp.le)
    rw [AxisSurvey.rate,spinRatio]
    field_simp
    ring
  have b := (((tendsto_const_nhds (x:=(1:ℝ))).sub t).div t (positive F).ne').pow 2
  rw [k] at b
  exact b

theorem bottom_limit (h : Recorded p U F 0) :
    Tendsto (fun j => (measured p j).bottom) atTop (𝓝 (power F)) := by
  have k : Tendsto (fun j : ℕ => (j:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have w := (top_limit h).sub (tendsto_const_nhds (x:=allowance p+1) |>.div_atTop k)
  rw [sub_zero] at w
  exact w

theorem eventually_tight (h : Recorded p U F 0) :
    ∀ᶠ j in atTop, (measured p j).fits F ∧ 1 < (measured p j).bottom := by
  filter_upwards [eventually_gt_atTop 0,(bottom_limit h).eventually_const_lt (above_one F)]
    with j t r using ⟨tight h t r.le,r⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
