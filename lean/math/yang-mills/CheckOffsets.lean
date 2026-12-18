import CheckWidth

/-!
# The spatial test in actual finite volumes

Separate space and time before rounding, then take exactly the
ordered cutoff and volume limits of the matching construction.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Mirror WilsonAxes WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

variable {z : Spacetime}

def offset (b : ℕ × ℕ) (z : Spacetime) (e : z timeAxis = 0) : M.Plane b :=
  ⟨node M.run.family (symmetric M.run.family) b.2 (M.data.periods b.1) z, by
    simp [node,symmetric,e]
    exact Int.cast_zero⟩

def location (i : ℕ) := spine timeAxis ((i:ℝ)+1)

theorem location_pos (i : ℕ) : location i ∈ above timeAxis :=
  spine_above _ (by positivity)

theorem moved_pos (i : ℕ) (e : z timeAxis = 0) :
    location i + z ∈ above timeAxis := by
  simp [above,location,e]
  positivity

def atSite (i : ℕ) (z : Spacetime) : Raw M.run.family :=
  [(location i + z,M.data.energy)]

theorem atSite_future (i : ℕ) (e : z timeAxis = 0) :
    M.atSite i z ∈ Future M.run.family :=
  (single _ (x:=location i+z) (moved_pos i e)).property

theorem probe_orbit (i : ℕ) :
    orbit M.probe 1 i = [(location i,M.data.energy)] := by
  simp only [probe,orbit,shift,Reflected.move,List.map_cons,List.map_nil,Nat.cast_one,one_mul,
    along_eq,location,spine,add_smul,one_smul]
  rw [add_comm]

theorem location_sum (b : ℕ × ℕ) (i : ℕ) (e : z timeAxis = 0) :
    let R := node M.run.family (symmetric M.run.family) b.2 (M.data.periods b.1)
    R (location i + z) = R (location i) + (M.offset b z e).val := by
  intro R
  funext j
  by_cases h : j = timeAxis
  · subst j
    simp [R,offset,node,symmetric,e]
    exact (add_zero _).symm.trans (congrArg (_ + ·) Int.cast_zero.symm)
  have q : location i j = 0 := spine_side (side_iff.mpr h) _
  simp [R,offset,node,symmetric,q]
  exact (zero_add _).symm.trans (congrArg (· + _) Int.cast_zero.symm)

theorem location_read (b : ℕ × ℕ) (i : ℕ) (e : z timeAxis = 0) :
    let R := Reflected.observable M.data.lattice (symmetric M.run.family) b.2
      (M.data.periods b.1)
    (R (orbit M.probe 1 i)).comp (shifted G.val (M.offset b z e).val) = R (M.atSite i z) := by
  intro R
  apply ContinuousMap.ext
  intro U
  rw [M.probe_orbit]
  simp only [atSite,R,ContinuousMap.comp_apply,Reflected.observable,ContinuousMap.coe_mk,
    Reflected.value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,M.location_sum b i e,M.data.lattice.translate]
  rfl

def mixed (b : ℕ × ℕ) (i j : ℕ) (z : Spacetime) :=
  kernelAt M.data.lattice M.data.periods b (orbit M.probe 1 i) (M.atSite j z)

theorem offset_formula (b : ℕ × ℕ) (n : ℕ) (e : z timeAxis = 0) :
    M.response b n (M.offset b z e) =
      M.mixed b (2*n+1) 1 z - M.mixed b (2*n+1) 0 z -
        (M.mixed b (2*n) 1 z - M.mixed b (2*n) 0 z) := by
  let C := M.run.family
  let m := M.data.periods b.1
  have := C.probability
  have := C.invariantHaar
  have : IsProbabilityMeasure (wilsonLaw G.val (C.period m * C.denominator b.2)
      (C.beta b.2 m) C.haar) := by
    rw [law_eq]
    exact WilsonResampling.tilt_prob _ _ (WilsonResampling.density_pos _)
  have a : (insertionDelta M.data.lattice b.2 m 1 0 M.probe).comp
      (shifted G.val (M.offset b z e).val) =
      Reflected.observable M.data.lattice (symmetric C) b.2 m (M.atSite 1 z) -
      Reflected.observable M.data.lattice (symmetric C) b.2 m (M.atSite 0 z) := by
    rw [← M.location_read b 1 e,← M.location_read b 0 e]
    rfl
  unfold response Spatial.displacedPair Spatial.innerAt
  rw [a,insertionDelta,WilsonPairing.sub_left,WilsonPairing.sub_right,WilsonPairing.sub_right]
  rfl

theorem mixed_limit (i j : ℕ) (e : z timeAxis = 0) :
    Tendsto (fun b => M.mixed b i j z) latticeLimit (𝓝 (M.data.density
      (location i + (location j + z)))) := by
  have h := kernel_limit M.data.lattice M.data.readings
    (orbit_good M.probe_future 1 i) (M.atSite_future j e)
  have b := M.data.single_base ⟨_,location_pos i⟩ ⟨_,moved_pos j e⟩
  rw [show WilsonLaplace.mirror timeAxis (location i) = location i from mirror_spine _ _] at b
  unfold mixed
  rw [← b]
  rw [M.probe_orbit] at h ⊢
  exact h

theorem at_stamp (n : ℕ) :
    location (2*n) + location 0 = spine timeAxis (stamp n) := by
  simp only [location,stamp,spine,← add_smul,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem location_next (n : ℕ) :
    location (n+1) = location n + axis timeAxis := by
  simp only [location,spine,Nat.cast_succ,add_smul,one_smul]

theorem response_limit (n : ℕ) (e : z timeAxis = 0) :
    Tendsto (fun b => M.response b n (M.offset b z e)) latticeLimit
      (𝓝 (WilsonLaplace.increment timeAxis M.data.density (spine timeAxis (stamp n) + z))) := by
  simp only [M.offset_formula _ _ e]
  have h := ((M.mixed_limit (2*n+1) 1 e).sub (M.mixed_limit (2*n+1) 0 e)).sub
    ((M.mixed_limit (2*n) 1 e).sub (M.mixed_limit (2*n) 0 e))
  have a (i j : ℕ) : location (i+1) + (location j + z) =
      location i + (location j + z) + axis timeAxis := by rw [location_next]; abel
  have c (i : ℕ) : location i + (location 1 + z) =
      location i + (location 0 + z) + axis timeAxis := by rw [location_next 0]; abel
  rw [a,a,c,← add_assoc _ _ z,at_stamp] at h
  convert h using 2
  unfold WilsonLaplace.increment WilsonLaplace.forward
  ring

def lateral (b : ℕ × ℕ) (n : ℕ) (i : Axis) (s : ℝ) :=
  if e : i ∈ side timeAxis then
    M.response b n (M.offset b (s • axis i) (by simp [axis,(side_iff.mp e).symm]))
  else M.reading b n

def lossReading (b : ℕ × ℕ) (n : ℕ) (s : ℝ) :=
  ∑ i ∈ side timeAxis, ((M.reading b n - M.lateral b n i s) +
    (M.reading b n - M.lateral b n i (-s)))

theorem lossReading_limit (n : ℕ) (s : ℝ) :
    Tendsto (fun b => M.lossReading b n s) latticeLimit (𝓝 (M.spatialLoss n s)) := by
  unfold spatialLoss transverse lossReading
  apply tendsto_finsetSum
  intro i h
  have t (r : ℝ) : Tendsto (fun b => M.lateral b n i r) latticeLimit
      (𝓝 (across timeAxis i (WilsonLaplace.increment timeAxis M.data.density) (stamp n) r)) := by
    simp only [lateral,dif_pos h]
    exact M.response_limit n _
  have e : across timeAxis i (WilsonLaplace.increment timeAxis M.data.density) (stamp n) 0 =
      M.level n := by
    rw [across,zero_smul,add_zero,← M.level_eq]
    exact increment_system M.data.density_balance M.data.density_positive M.data.density_anti
      M.density_limit (fun _ p => M.density_above p) (stamp n)
  have u : Tendsto (fun b => M.reading b n) latticeLimit (𝓝 (M.level n)) := M.reading_limit n
  rw [WilsonLaplace.loss,e,show ∀ x y z : ℝ, 2*x-y-z = (x-y)+(x-z) by intros; ring]
  exact (u.sub (t s)).add (u.sub (t (-s)))

theorem lossReading_bounds :
    ∀ᶠ b in latticeLimit, ∀ n, n ≤ M.room b → ∀ s,
      0 ≤ M.lossReading b n s ∧ M.lossReading b n s ≤ 12 * M.reading b n := by
  filter_upwards [M.response_max] with b j
  intro n h s
  have v (i : Axis) (e : i ∈ side timeAxis) (z : ℝ) :
      |M.lateral b n i z| ≤ M.reading b n := by
    rw [lateral,dif_pos e]
    exact (j n h).2 _
  constructor
  · exact Finset.sum_nonneg fun i e => add_nonneg
      (sub_nonneg.mpr (abs_le.mp (v i e s)).2) (sub_nonneg.mpr (abs_le.mp (v i e (-s))).2)
  have t : 12 * M.reading b n = ∑ _i ∈ side timeAxis, 4*M.reading b n := by
    rw [Finset.sum_const,card_side,nsmul_eq_mul]
    push_cast
    ring
  rw [t]
  refine Finset.sum_le_sum fun i e => ?_
  linarith only [(abs_le.mp (v i e s)).1,(abs_le.mp (v i e (-s))).1]

/-- The source, cutoff and box are unchanged in all six comparisons.
The test permits a fractional loss as small as c divided by the time
separation. -/
def SpatialTest :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, ∃ᶠ b in latticeLimit,
    c * M.reading b n ≤ stamp n * M.lossReading b n 1

theorem spatial_iff : M.SpatialTest ↔ 0 < M.energyRate := by
  rw [M.width_iff]
  constructor
  · rintro ⟨c,p,h⟩
    refine ⟨c,p,h.mono fun n u => ?_⟩
    exact le_of_tendsto_of_tendsto_of_frequently ((M.reading_limit n).const_mul c)
      ((M.lossReading_limit n 1).const_mul (stamp n)) u
  rintro ⟨c,p,h⟩
  refine ⟨c/2,half_pos p,h.mono fun n u => ?_⟩
  exact (((M.reading_limit n).const_mul _).eventually_lt
    ((M.lossReading_limit n 1).const_mul _) ((mul_lt_mul_of_pos_right
      (half_lt_self p) (M.level_pos n)).trans_le u)).frequently.mono fun _ e => e.le

theorem spatial_gap (j : M.SpatialTest) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have h := M.spatial_iff.mp j
  exact ⟨_,by positivity,M.gap_of_energyRate h⟩

theorem lossless_of_no_gap (e : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit, stamp n * M.lossReading b n 1 < ε * M.reading b n := by
  have j := mt M.spatial_gap e
  unfold SpatialTest at j
  push Not at j
  exact j ε h

end MatchedModel

theorem matched_of_spatial (h : ∀ G, ∃ M : MatchedModel G, M.SpatialTest) : MatchedGap :=
  matched_gap_iff.mpr fun G => by
    obtain ⟨M,e⟩ := h G
    exact ⟨M,M.spatial_gap e⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.response_limit
#print axioms WilsonPublicCheck.MatchedModel.lossReading_limit
#print axioms WilsonPublicCheck.MatchedModel.lossReading_bounds
#print axioms WilsonPublicCheck.MatchedModel.spatial_iff
#print axioms WilsonPublicCheck.MatchedModel.lossless_of_no_gap
#print axioms WilsonPublicCheck.matched_of_spatial
