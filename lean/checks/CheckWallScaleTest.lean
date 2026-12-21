import checks.CheckWallDrop

/-!
# Fixing the detector width and dropping the odd constraint

The half-width k⌈√t⌉ is set before the period and cutoff. An arbitrary
continuous detector reads one slab of wall links. Compare its overlap
with the energy gradient against the overlap of the identical detector
one slab width farther along the same axis. The penalty is the squared
norm of just one detector.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory UnsolvedTargets UnsolvedTargets.Infrared MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def prescribed (k : ℕ) (n : ℕ) := WallScale.width k (stamp n)

theorem prescribed_budget (k n : ℕ) :
    (2*(prescribed k n:ℝ))^2 ≤ 64*(k:ℝ)^2*stamp n ∧
    (2*((2*prescribed k n:ℕ):ℝ))^2 ≤ 64*(k:ℝ)^2*stamp n := by
  have g := WallScale.budget k (show 1 ≤ stamp n by unfold stamp; linarith)
  constructor
  · unfold prescribed
    linarith only [g,sq_nonneg (WallScale.width k (stamp n):ℝ)]
  push_cast
  exact g

def adjacent (k : ℕ) (ε : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let L := prescribed k x.1 * (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ y a, Reads (patch σ y L T) a ∧
    ε*(2*M.unitLoss i.val x) ≤ changeScore σ y C.haar (C.beta b.2 m) L F a

variable {D ε : ℝ} {N k : ℕ}

theorem room_at (k : ℕ) (n : ℕ) : ∀ᶠ x in lateBoxes,
    n*(prescribed k x.1*(M.run.family.denominator x.2.2).val) ≤
      half M.run.family x.2.2 (M.data.periods x.2.1) := by
  filter_upwards [M.block_room n (64*(k:ℝ)^2)] with x h
  exact h _ (prescribed_budget k x.1).1

theorem adjacent_capture (p : 0 < k) : ∀ᶠ x in lateBoxes,
    M.adjacent i k ε x → M.captured i.property (64*(k:ℝ)^2) (ε/16) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have s : (Equiv.swap timeAxis i.val).symm timeAxis ≠ timeAxis := by
    simpa using side_iff.mp i.property
  filter_upwards [M.room_at k 4] with x room
  rintro ⟨y,a,h,e⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let R := (C.denominator x.2.2).val
  let w := prescribed k x.1
  have ht := even_period M.data.trajectory x.2.2 m
  have hpos := (C.period m * C.denominator x.2.2).property
  have small : 4*(w*R) < (C.period m * C.denominator x.2.2).val := by
    change 4*(w*R) ≤ half C x.2.2 m at room
    change (C.period m * C.denominator x.2.2).val = 2*half C x.2.2 m at ht
    have hp : 0 < 2*half C x.2.2 m := lt_of_lt_of_eq hpos ht
    rw [ht]
    exact lt_of_le_of_lt room (by omega)
  have wp : 0 < w := WallScale.positive p (stamp_pos _)
  have d := reflect_choice _ _ _ _ s small _ a h e
  rw [← show ε / 16 * (2*M.unitLoss i.val x) = ε*(2*M.unitLoss i.val x)/16 by ring] at d
  rcases d with d|d
  · exact ⟨w,wp,(prescribed_budget k x.1).1,y,d⟩
  refine ⟨2*w,by positivity,(prescribed_budget k x.1).2,y,?_⟩
  rw [Nat.mul_assoc]
  exact d

theorem capture_adjacent (d : 0 < D) (n : 0 < N) (q : 4 ≤ (N:ℝ)*ε) :
    ∀ᶠ x in lateBoxes, M.captured i.property D ε x →
      M.adjacent i ⌈Real.sqrt D⌉₊ (ε/(4*(N:ℝ)^2)) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let k := ⌈Real.sqrt D⌉₊
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [M.room_at k N,M.room_at k 2,M.unitLoss_pos i.property,vis] with x room r b u
  rintro ⟨w,_,wh,y,a⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let T := half C x.2.2 m
  let R := (C.denominator x.2.2).val
  let K := prescribed k x.1 * R
  let σ := Equiv.swap timeAxis i.val
  let f := M.singleInsertion x.2 x.1
  let z := M.gridStep x.2 i.property 1
  let F := SideMirror.gradient f z
  let P := rp C.haar (C.beta x.2.2 m) (l := C.period m * C.denominator x.2.2)
  have ht := even_period M.data.trajectory x.2.2 m
  have small : 2*K < (C.period m * C.denominator x.2.2).val := by
    have hpos := (C.period m * C.denominator x.2.2).property
    change 2*K ≤ T at r
    change (C.period m * C.denominator x.2.2).val = 2*T at ht
    have hp : 0 < 2*T := lt_of_lt_of_eq hpos ht
    rw [ht]
    exact lt_of_le_of_lt r (by omega)
  have size : w * R ≤ K := Nat.mul_le_mul_right _ (WallScale.covers d wh)
  obtain ⟨y',s⟩ := score_increases (T := T) σ y C.haar (C.beta x.2.2 m) small size F
  obtain ⟨a',o,v,j⟩ := (block_best C.haar (C.beta x.2.2 m) K σ y' T F).1
  have l : P F F = 2 * M.unitLoss i.val x := by
    have e := M.raw_formula x.2 i.property x.1 1
    rw [Nat.cast_one] at e
    rw [unitLoss,e]
    exact change_sq _ _ _ _
  have vf : InSlab T f := fun _ _ t => u _ _ (t.mono subset_union_left)
  have vz : InSlab T (moved f z) := fun _ _ t => u _ _ fun _ k => t (Or.inl (inside z k))
  have p : 0 < P F F := l.symm ▸ mul_pos (by norm_num) b
  have h : ε * P F F ≤ score (wilsonLaw G.val _ (C.beta x.2.2 m) C.haar) F
      (a'.comp (frame σ G.val y')) := by
    rw [l,j]
    exact a.trans s
  obtain ⟨t,a'',read,score'⟩ := neighbor_witness σ y' C.haar (C.beta x.2.2 m)
    (w := prescribed k x.1) ht z (M.unit_grid _ i.property) o v (vf.sub vz) room n q p h
  exact ⟨t,a'',read,(congrArg (fun c => ε/(4*(N:ℝ)^2)*c) l.symm).le.trans score'⟩

end MatchedModel

def AdjacentCapture :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ k : ℕ, 0 < k ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x in late, M.adjacent i k ε x

theorem adjacent_iff : WilsonLocalization ↔ AdjacentCapture := by
  constructor
  · intro h G
    obtain ⟨M,i,D,ε,d,p,u⟩ := h G
    obtain ⟨N,n,q⟩ := WallScale.number p
    refine ⟨M,i,⌈Real.sqrt D⌉₊,Nat.ceil_pos.mpr (Real.sqrt_pos.mpr d),ε/(4*(N:ℝ)^2),by positivity,?_⟩
    exact (((M.late_capture i D ε).mp u).and_eventually
      (M.capture_adjacent i d n q)).mono fun _ a => a.2 a.1
  intro h G
  obtain ⟨M,i,k,c,ε,p,u⟩ := h G
  exact ⟨M,i,64*(k:ℝ)^2,ε/16,by positivity,by positivity,(M.late_capture i _ _).mpr
    ((u.and_eventually (M.adjacent_capture i c)).mono fun _ a => a.2 a.1)⟩

theorem matched_of_adjacent (h : AdjacentCapture) : MatchedGap :=
  matched_of_localization (adjacent_iff.mpr h)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.prescribed
#print axioms WilsonPublicCheck.MatchedModel.prescribed_budget
#print axioms WilsonPublicCheck.MatchedModel.adjacent
#print axioms WilsonPublicCheck.MatchedModel.room_at
#print axioms WilsonPublicCheck.MatchedModel.adjacent_capture
#print axioms WilsonPublicCheck.MatchedModel.capture_adjacent
#print axioms WilsonPublicCheck.AdjacentCapture
#print axioms WilsonPublicCheck.adjacent_iff
#print axioms WilsonPublicCheck.matched_of_adjacent
