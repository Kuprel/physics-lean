import CheckOddTest

/-!
# Orthogonal projection to odd wall detectors

The odd part of a target is orthogonal to every even detector.
Taking the odd part cannot increase the squared norm. This allows
conditional averaging on the common supporting links.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace SideMirror
attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable (L : ℕ)

def middle (g : GaugeGroup) (l : ℕ+) : C(Configuration g l,Configuration g l) :=
  (reversal g l).comp (advance g l (2*L))

theorem middle_twice (U : Configuration g l) : middle L g l (middle L g l U) = U := by
  change timeMirrorLinks (advance g l (2*L) (timeMirrorLinks (advance g l (2*L) U))) = U
  rw [advance_mirror,twice_links]

def oddPart (f : C(Configuration g l,ℂ)) := ((1:ℝ)/2) • (f - f.comp (middle L g l))

theorem odd_value (f : C(Configuration g l,ℂ)) (U : Configuration g l) :
    oddPart L f (middle L g l U) = -oddPart L f U := by
  simp only [oddPart,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.comp_apply,
    middle_twice,← smul_neg,neg_sub]

theorem odd_fixed {a : C(Configuration g l,ℂ)} (p : ∀ U, a (middle L g l U) = -a U) :
    oddPart L a = a := by
  apply ContinuousMap.ext
  intro U
  simp only [oddPart,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    ContinuousMap.comp_apply,p,sub_neg_eq_add,← two_smul ℝ,smul_smul]
  norm_num

theorem moment_id (μ : Measure (Configuration g l)) (f a : C(Configuration g l,ℂ)) :
    moment μ f a = reflect μ (ContinuousMap.id _) a f := by
  simp only [moment,reflect,ContinuousMap.id_apply,mul_comm]

theorem odd_adjoint (f a : C(Configuration g l,ℂ)) :
    moment (wilsonLaw g l β ν) (oddPart L f) a =
      moment (wilsonLaw g l β ν) f (oddPart L a) := by
  have h : MeasurePreserving (middle L g l) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (reversal_law ν l β).comp (shift_law ν (jump l (2*L)) β)
  have j := moment_map _ h f (a.comp (middle L g l))
  have e : (a.comp (middle L g l)).comp (middle L g l) = a :=
    ContinuousMap.ext fun x => congrArg a (middle_twice L x)
  rw [e,moment_id,moment_id _ f] at j
  rw [moment_id,moment_id,oddPart,oddPart,scale_right,scale_left,sub_right,sub_left,j]

omit [ν.IsHaarMeasure] in
theorem square_pos (a : C(Configuration g l,ℂ)) :
    0 ≤ moment (wilsonLaw g l β ν) a a := by
  rw [law_eq,moment_split _ (density_pos _)]
  exact add_nonneg (mean_square _ _ (density_pos _) _) (mean_square _ _ (density_pos _) _)

theorem odd_contract (a : C(Configuration g l,ℂ)) :
    moment (wilsonLaw g l β ν) (oddPart L a) (oddPart L a) ≤
      moment (wilsonLaw g l β ν) a a := by
  have v := square_pos ν β (a - oddPart L a)
  have k := odd_adjoint ν β L a a
  have j := odd_adjoint ν β L a (oddPart L a)
  rw [odd_fixed L (odd_value L a)] at j
  simp only [moment_id,sub_left,sub_right] at v k j ⊢
  linarith only [v,k,j]

theorem odd_better (f a : C(Configuration g l,ℂ)) :
    score (wilsonLaw g l β ν) (oddPart L f) a ≤
      score (wilsonLaw g l β ν) f (oddPart L a) := by
  rw [score,score,odd_adjoint]
  exact sub_le_sub_left (odd_contract ν β L a) _

def commonLinks (A : Set (Link l)) :=
  A ∩ (bonds l ⁻¹' (slide (jump l (2*L)) ⁻¹' A))

theorem reads_middle (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    Reads A (f.comp (middle L g l)) ↔
      Reads (bonds l ⁻¹' (slide (jump l (2*L)) ⁻¹' A)) f := by
  rw [← reads_reverse]
  exact reads_frame (Equiv.refl Axis) (jump l (2*L)) A (f.comp (reversal g l))

theorem reads_common (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    Reads (commonLinks L A) f ↔ Reads A f ∧ Reads A (f.comp (middle L g l)) := by
  rw [reads_middle]
  exact ⟨fun v => ⟨v.mono inter_subset_left,v.mono inter_subset_right⟩,
    fun ⟨u,v⟩ => u.inter v⟩

theorem odd_best (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    IsGreatest {s : ℝ | ∃ a, Reads A a ∧ (∀ U, a (middle L g l U) = -a U) ∧
      score (wilsonLaw g l β ν) f a = s}
      (retained ν β (commonLinks L A) (oddPart L f)) := by
  have h := retained_best ν β (commonLinks L A) (oddPart L f)
  have bound (a : C(Configuration g l,ℂ)) (p : Reads A a)
      (e : ∀ U, a (middle L g l U) = -a U) :
      score (wilsonLaw g l β ν) f a ≤ retained ν β (commonLinks L A) (oddPart L f) := by
    have w : Reads (commonLinks L A) a := (reads_common L A a).mpr
      ⟨p,fun U V b => by simp only [ContinuousMap.comp_apply,e,p U V b]⟩
    have j : score (wilsonLaw g l β ν) (oddPart L f) a = score (wilsonLaw g l β ν) f a := by
      rw [score,score,odd_adjoint,odd_fixed L e]
    exact h.2 ⟨a,w,j⟩
  constructor
  · obtain ⟨a,w,b⟩ := h.1
    obtain ⟨p,q⟩ := (reads_common L A a).mp w
    have k : Reads A (oddPart L a) := by
      intro U V r
      simp only [oddPart,ContinuousMap.smul_apply,ContinuousMap.sub_apply,p U V r,q U V r]
    exact ⟨_,k,odd_value L a,le_antisymm (bound _ k (odd_value L a))
      (b ▸ odd_better ν β L f a)⟩
  rintro _ ⟨a,p,e,rfl⟩
  exact bound _ p e


variable (σ : Equiv.Perm Axis) (z : Site l) (T : ℕ)

def oddScore (f : C(Configuration g l,ℂ)) :=
  let A := (front l (2*L) ∪ walls l (2*L)) ∩ (coordinates σ z ⁻¹' walls l T)
  retained ν β (commonLinks L A) (oddPart L (f.comp (restore σ z g)))

theorem block_best (f : C(Configuration g l,ℂ)) :
    IsGreatest {s : ℝ | ∃ a, OddBlock L a ∧ OnWalls T (a.comp (frame σ g z)) ∧
      score (wilsonLaw g l β ν) f (a.comp (frame σ g z)) = s}
      (oddScore ν β L σ z T f) := by
  let A := (front l (2*L) ∪ walls l (2*L)) ∩ (coordinates σ z ⁻¹' walls l T)
  have h := odd_best ν β L A (f.comp (restore σ z g))
  have k : MeasurePreserving (frame σ g z) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν z β)
  have e : (f.comp (restore σ z g)).comp (frame σ g z) = f :=
    ContinuousMap.ext fun U => congrArg f (restore_frame σ z U)
  have b (a : C(Configuration g l,ℂ)) :
      score (wilsonLaw g l β ν) f (a.comp (frame σ g z)) =
      score (wilsonLaw g l β ν) (f.comp (restore σ z g)) a := by
    have j := moment_map _ k (f.comp (restore σ z g)) a
    rw [e] at j
    rw [score,score,j,moment_map _ k]
  constructor
  · obtain ⟨a,w,p,q⟩ := h.1
    exact ⟨a,⟨w.mono inter_subset_left,p⟩,(reads_frame σ z _ a).mpr (w.mono inter_subset_right),
      (b a).trans q⟩
  rintro _ ⟨a,⟨u,p⟩,v,rfl⟩
  have w : Reads (front l (2*L) ∪ walls l (2*L)) a := u
  exact h.2 ⟨a,w.inter ((reads_frame σ z (walls l T) a).mp v),p,(b a).symm⟩

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {N : ℕ} {D ε : ℝ}

/-- At least a fraction ε of the squared norm of the unit spatial
difference is retained by the odd projection on a wall slab. -/
def captured (a : i ∈ side timeAxis) (D ε : ℝ) (x : ℕ × ℕ × ℕ) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let n := x.1
  let b := x.2
  let m := M.data.periods b.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b n) (M.gridStep b a 1)
  let σ := Equiv.swap timeAxis i
  exact ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D*stamp n ∧ ∃ y,
    ε*(2*M.unitLoss i x) ≤ oddScore C.haar (C.beta b.2 m) (w*R) σ y T F

theorem block_room (N : ℕ) (D : ℝ) :
    ∀ᶠ x in lateBoxes, ∀ w : ℕ, (2*(w:ℝ))^2 ≤ D*stamp x.1 →
      N*(w*(M.run.family.denominator x.2.2).val) ≤
        half M.run.family x.2.2 (M.data.periods x.2.1) := by
  apply eventually_curry_iff.mpr
  filter_upwards with n
  obtain ⟨k,e⟩ := exists_nat_gt (D*stamp n)
  have h : Tendsto (fun j => (M.run.family.period (M.data.periods j)).val) atTop atTop :=
    M.run.family.periodStrict.tendsto_atTop.comp M.data.increasing.tendsto_atTop
  apply eventually_curry_iff.mpr
  filter_upwards [h.eventually (eventually_ge_atTop (2*N*k))] with j r
  filter_upwards with l
  intro w b
  have a : (w:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) w)
  have q : w ≤ k := by
    exact_mod_cast (show (w:ℝ) ≤ k by nlinarith only [a,b,e,sq_nonneg (w:ℝ)])
  have z := (Nat.mul_le_mul_left (2*N) q).trans r
  dsimp only [half,PNat.mul_coe]
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ)),mul_comm _ 2,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ z

theorem odd_of_capture (a : i ∈ side timeAxis) (v : 4 ≤ (N:ℝ)*ε)
    (h : ∃ᶠ x in lateBoxes, M.captured a D ε x) :
    ∃ᶠ x in lateBoxes, M.oddTrial a N D x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  refine (h.and_eventually ((M.block_room N D).and (M.unitLoss_pos a))).mono ?_
  rintro x ⟨⟨w,p,q,y,k⟩,r,b⟩
  let C := M.run.family
  let F := SideMirror.gradient (M.singleInsertion x.2 x.1) (M.gridStep x.2 a 1)
  let m := M.data.periods x.2.1
  obtain ⟨u,j,l,s⟩ := (block_best C.haar (C.beta x.2.2 m) (w*(C.denominator x.2.2).val)
    (Equiv.swap timeAxis i) y (half C x.2.2 m) F).1
  refine ⟨w,p,q,r w q,y,u,j,l,?_⟩
  rw [s]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg N))
  linarith only [mul_le_mul_of_nonneg_right v b.le]

theorem capture_gap (a : i ∈ side timeAxis) (q : 0 < D) (p : 0 < ε)
    (h : ∃ᶠ x in lateBoxes, M.captured a D ε x) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint M.spectrum (Ioo 0 δ) := by
  obtain ⟨N,b⟩ := exists_nat_gt (4/ε)
  have v := (div_lt_iff₀ p).mp b
  have u : 0 < N := by
    exact_mod_cast (show 0 < (N:ℝ) from lt_trans (by positivity) b)
  exact ⟨_,M.odd_gap a u q (M.odd_of_capture a v.le h)⟩

theorem capture_vanishes (a : i ∈ side timeAxis) (q : 0 < D) (p : 0 < ε)
    (h : M.energyRate = 0) : ∀ᶠ x in lateBoxes, ¬M.captured a D ε x := by
  by_contra! k
  obtain ⟨N,b⟩ := exists_nat_gt (4/ε)
  have v := (div_lt_iff₀ p).mp b
  have u : 0 < N := by
    exact_mod_cast (show 0 < (N:ℝ) from lt_trans (by positivity) b)
  have j := M.odd_rate a u q (M.odd_of_capture a v.le k)
  rw [h] at j
  exact (by positivity : 0 < 5/(27*(N:ℝ)^3*D)).not_ge j

end MatchedModel

open MatchedModel in
theorem matched_of_capture
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ D ε : ℝ,
      0 < D ∧ 0 < ε ∧ ∃ᶠ x in lateBoxes, M.captured a D ε x) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,D,ε,q,p,u⟩ := h G
  exact ⟨M,M.capture_gap a q p u⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.odd_best
#print axioms WilsonPublicCheck.SideMirror.block_best
#print axioms WilsonPublicCheck.MatchedModel.capture_vanishes
#print axioms WilsonPublicCheck.matched_of_capture
