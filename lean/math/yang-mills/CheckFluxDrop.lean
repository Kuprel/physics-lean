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

theorem offAxis_radial (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    M.offAxis i n s = delta M.radialData.response (stamp n) s := by
  have j (r : ℝ) (e : 0 < r) := Quartic.radial_response M.data.density_balance
    M.data.density_positive M.data.density_anti M.density_limit (fun _ u => M.density_above u)
    M.covariant_density a e s
  have u := stamp_pos n
  rw [offAxis,Quartic.increment_point _ _ _ _ _ M.plateau,
    j _ u,j _ (by positivity),j _ (by positivity)]
  rfl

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

theorem offAxis_from_bend (a : i ∈ side timeAxis) (q : 0 < s)
    (h : change (M.radialData.fluxCore s) (stamp n) < -(5*K)) :
    ∃ u ∈ Ioo 0 s, M.offAxis i n u < -K := by
  obtain ⟨u,k,v⟩ := M.radialData.response_of_core (stamp_pos n) q h
  exact ⟨u,k,by rwa [M.offAxis_radial a]⟩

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

/-- The six readings can always be taken with y² = 0.9 (t + 2)². -/
theorem cone_drop (n : ℕ) :
    M.RadialDrop (9/10*(stamp n+2)^2/stamp n) n := by
  have u := cone_pos n
  apply M.drop_from_bend u
  · rw [cone_sq,div_mul_cancel₀ _ (stamp_pos n).ne']
  apply (M.radialData.cone_core (stamp_two n) u
    (by rw [cone_sq]; linarith) (cone_lt n).le).1.trans_lt
  exact neg_neg_of_pos (div_pos (M.second_strict _ (radius_pos u _)) (by norm_num))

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

theorem cone_margin (a : i ∈ side timeAxis) (n : ℕ) :
    ∃ u ∈ Ioo 0 (coneRadius n), ∀ᶠ b in latticeLimit,
      M.lateral b n i u < -(M.reading b (nextIndex (radius (coneRadius n) (stamp n+2)))/351) := by
  have p := cone_pos n
  have h := (M.radialData.cone_core (stamp_two n) p
    (by rw [cone_sq]; linarith) (cone_lt n).le).1
  have r := radius_pos p (stamp n+2)
  have z := M.level_at_radius r
  obtain ⟨u,k,v⟩ := M.offAxis_from_bend (n:=n) (K:=M.level (nextIndex (radius (coneRadius n)
    (stamp n+2)))/351) a p (by linarith only [h,z,M.second_strict _ r])
  exact ⟨u,k,(M.lateral_limit a n u).eventually_lt ((M.reading_limit _).div_const _).neg v⟩

theorem last_margin (a : i ∈ side timeAxis) (n : ℕ) :
    ∃ u ∈ Ioo 0 (stamp n+2), ∀ᶠ b in latticeLimit,
      M.lateral b n i u < -(M.reading b (nextIndex (radius (stamp n+2) (stamp n+2)))/36) := by
  have p : 0 < stamp n+2 := by linarith only [stamp_pos n]
  have h := (M.radialData.cone_core (stamp_two n) p
    (by linarith only [sq_nonneg (stamp n+2)]) le_rfl).2 rfl
  have r := radius_pos p (stamp n+2)
  have z := M.level_at_radius r
  obtain ⟨u,k,v⟩ := M.offAxis_from_bend (n:=n) (K:=M.level (nextIndex (radius (stamp n+2)
    (stamp n+2)))/36) a p (by linarith only [h,z,M.second_strict _ r])
  exact ⟨u,k,(M.lateral_limit a n u).eventually_lt ((M.reading_limit _).div_const _).neg v⟩

theorem first_cone_bound :
    ∀ᶠ x in lateBoxes, M.firstCrossing x ≤ 9/10*(stamp x.1+2)^2/stamp x.1 := by
  apply eventually_curry_iff.mpr
  exact Eventually.of_forall fun n =>
    (M.crossing_of_drop (M.cone_drop n)).mono fun _ h => M.first_le h

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.cone_drop
#print axioms WilsonPublicCheck.MatchedModel.cone_margin
#print axioms WilsonPublicCheck.MatchedModel.last_margin
#print axioms WilsonPublicCheck.MatchedModel.first_cone_bound
