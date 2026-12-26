import CheckPairedWalls
import CheckSpatialDoublingValues
import CheckWallResponseValues

/-!
# A Wilson wall test for the mass gap

For an integer physical distance d, take the two spatial differences
from a common midpoint toward the left and the right. Test them with
a pair of wall functions related by a side reflection. An average
score strictly above one half of the attainable score rules out
near-quadratic growth of the loss from d to 2d.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n d : ℕ} {D c : ℝ}

theorem paired_finite (a : i ∈ side timeAxis) (p : 0 < c) (e : c ≤ 1) (n d : ℕ) :
    ∀ᶠ b in latticeLimit, M.pairedTrial a c n d b →
      M.reading b n - M.lateral b n i (2*d) ≤
        (4-4*c^2)*(M.reading b n - M.lateral b n i d) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop n)] with b x y
  unfold room at y
  let C := M.run.family
  let m := M.data.periods b.1
  let N := b.2
  let f := insertionDelta M.data.lattice N m 1 n M.probe
  let P := rp C.haar (C.beta N m) (l:=C.period m*C.denominator N)
  have v : ∀ U V, EqOn U V (front _ (half C N m)) → f U = f V :=
    fun U V q => congrArg₂ (· - ·) (front_visible x (n+1) (by omega) U V q)
      (front_visible x n (by omega) U V q)
  have j : M.reading b n = P f f :=
    (Spatial.increment_norm M.data.lattice M.probe_future 1 M.data.periods b
      M.data.trajectory n x y).symm
  have k (u : ℕ) : M.lateral b n i u = P f (moved f (M.gridStep b a u)) := by
    rw [lateral,dite_eq_left a,response,two_mul,Spatial.move _ M.probe_future _ _ _ _ n 0 n,
      zero_add]
    rfl
  have w : (2:ℝ)*d = ((2*d:ℕ):ℝ) := by push_cast; rfl
  intro r
  unfold pairedTrial at r
  dsimp only at r
  rw [j,k] at r
  rw [w,j,k,k,M.grid_twice]
  exact paired_loss C.haar _ (even_period M.data.trajectory N m) (M.gridStep b a d) v p e r

theorem paired_doubling (a : i ∈ side timeAxis) (p : 0 < c) (e : c ≤ 1)
    (h : ∃ᶠ b in latticeLimit, M.pairedTrial a c n d b) :
    M.sideLoss i n (2*d) ≤ (4-4*c^2)*M.sideLoss i n d := by
  apply le_of_tendsto_of_tendsto_of_frequently
    ((M.reading_limit n).sub (M.lateral_limit a n (2*d)))
    (((M.reading_limit n).sub (M.lateral_limit a n d)).const_mul _)
  exact (h.and_eventually (M.paired_finite a p e n d)).mono fun _ b => b.2 b.1

/-- An explicit excluded interval for any integer k with
(1-c²)^k < 1/100. The constants allow for integer rounding. -/
theorem quantitative_paired (a : i ∈ side timeAxis) (v : 0 < D) (p : 0 < c) (e : c ≤ 1)
    (h : M.PairedWalls a D c) {k : ℕ} (u : (1-c^2)^k < 1/100) :
    let δ := 3/(20*4^k*D)
    δ ≤ M.energyRate ∧ 0 < δ/8000000 ∧ Disjoint M.spectrum (Ioo 0 (δ/8000000)) := by
  have r : 3/(20*4^k*D) ≤ M.energyRate := by
    refine M.lower_of_doubling a v (q:=4-4*c^2) (by nlinarith) (k:=k) ?_ ?_
    · rwa [show (4-4*c^2)/4 = 1-c^2 by ring]
    filter_upwards [h] with n w
    exact fun d j f b => M.paired_doubling a p e (w d j f b)
  have b : 0 < 3/(20*4^k*D) := by positivity
  exact ⟨r,by positivity,M.data.energy_gap b ((M.fast_iff b).mpr r)⟩

theorem rate_of_paired (a : i ∈ side timeAxis) (v : 0 < D) (p : 0 < c) (e : c ≤ 1)
    (h : M.PairedWalls a D c) : 0 < M.energyRate := by
  refine M.rate_of_doubling a v (q:=4-4*c^2) (by nlinarith) (by nlinarith) ?_
  filter_upwards [h] with n w
  exact fun d u r b => M.paired_doubling a p e (w d u r b)

theorem gap_of_paired (a : i ∈ side timeAxis) (v : 0 < D) (p : 0 < c) (e : c ≤ 1)
    (h : M.PairedWalls a D c) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have r := M.rate_of_paired a v p e h
  exact ⟨_,by positivity,M.gap_of_energyRate r⟩

end MatchedModel

theorem matched_of_paired
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ D c : ℝ,
      0 < D ∧ 0 < c ∧ c ≤ 1 ∧ M.PairedWalls a D c) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,D,c,v,p,e,w⟩ := h G
  exact ⟨M,M.gap_of_paired a v p e w⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.paired_finite
#print axioms WilsonPublicCheck.MatchedModel.paired_doubling
#print axioms WilsonPublicCheck.MatchedModel.quantitative_paired
#print axioms WilsonPublicCheck.MatchedModel.gap_of_paired
#print axioms WilsonPublicCheck.matched_of_paired
