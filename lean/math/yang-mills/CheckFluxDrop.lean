import CheckRadialDrop
import math.WilsonFluxDrop

/-!
# A six-reading drop before the last time in the triple

The result holds from the first sampled separation. The comparison
reading in the margin is the first sampled time at or beyond the
Euclidean radius of the last axial measurement.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ} {s K D : ℝ}

theorem lateral_limit (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    Tendsto (fun b => M.lateral b n i s) latticeLimit (𝓝 (M.offAxis i n s)) := by
  simp only [lateral,dif_pos a]
  exact M.response_limit n _

theorem drop_from_bend (q : 0 < s) (d : s^2 ≤ D * stamp n)
    (h : change (M.radialData.fluxCore s) (stamp n) < 0) :
    M.RadialDrop D n := by
  obtain ⟨x,k,e⟩ := M.radialData.drop_of_core (stamp_pos n) q h
  refine ⟨x,s,k.1,k.2,d,?_⟩
  rwa [M.axialTriple_eq,M.axialTriple_eq]

def coneRadius (n : ℕ) := sqrt (9/10*(stamp n+2)^2)

theorem cone_sq (n : ℕ) : coneRadius n ^ 2 = 9/10*(stamp n+2)^2 :=
  sq_sqrt (by positivity)

theorem stamp_two (n : ℕ) : 2 ≤ stamp n := by
  unfold stamp
  exact le_add_of_nonneg_right (by positivity)

theorem cone_pos (n : ℕ) : 0 < coneRadius n := by
  have p := stamp_pos n
  unfold coneRadius
  positivity

theorem cone_lt (n : ℕ) : coneRadius n < stamp n + 2 := by
  have p := stamp_pos n
  rw [← sq_lt_sq₀ (cone_pos n).le (by positivity),cone_sq]
  linarith only [sq_pos_of_pos (show 0 < stamp n+2 by positivity)]

/-- Round up to the next time on the even grid. -/
def nextIndex (r : ℝ) := ⌈r / 2⌉₊ - 1

theorem nextIndex_bounds {r : ℝ} (p : 0 < r) :
    r ≤ stamp (nextIndex r) ∧ stamp (nextIndex r) < r+2 := by
  have h : 1 ≤ ⌈r / 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [stamp,nextIndex,Nat.cast_sub h,Nat.cast_one]
  constructor
  · linarith only [Nat.le_ceil (r/2)]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ r/2 by positivity)]

theorem level_at_radius {r : ℝ} (p : 0 < r) :
    M.level (nextIndex r) ≤ M.radialData.second r := by
  rw [← M.level_eq]
  exact (M.radialData.curvature_bounds (stamp_pos _)).2.trans
    (M.radialData.second_falls p (stamp_pos _) (nextIndex_bounds p).1)

end MatchedModel
end
end WilsonPublicCheck
