import checks.CheckWallDistances
import checks.CheckWallParity

/-!
# Quantitative parity recovery on a matched Wilson refinement

A detector of either parity, or of mixed parity, suffices on a slab.
The additional width in the conclusion is bounded unconditionally
using local radial data. A positive energy rate keeps this extra width
on the square root scale. Such a rate is also necessary for U24.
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

def freeAt (w : ℕ) (ε : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let L := w * (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ y a, Reads (patch σ y L T) a ∧
    ε*(2*M.unitLoss i.val x) ≤ score (wilsonLaw G.val _ (C.beta b.2 m) C.haar) F
      (a.comp (frame σ G.val y))

def oddAt (w : ℕ) (ε : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let L := w * (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ y, ε*(2*M.unitLoss i.val x) ≤ oddScore C.haar (C.beta b.2 m) L σ y T F

def unrestricted (D ε : ℝ) (x : Box) :=
  ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D*stamp x.1 ∧ M.freeAt i w ε x

variable {D ε : ℝ}

theorem forget_parity {x : Box} (u : M.captured i.property D ε x) :
    M.unrestricted i D ε x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨w,p,b,y,l⟩ := u
  let C := M.run.family
  let m := M.data.periods x.2.1
  let L := w * (C.denominator x.2.2).val
  let T := half C x.2.2 m
  let σ := Equiv.swap timeAxis i.val
  let F := SideMirror.gradient (M.singleInsertion x.2 x.1) (M.gridStep x.2 i.property 1)
  obtain ⟨a,s,v,j⟩ := (block_best C.haar (C.beta x.2.2 m) L σ y T F).1
  exact ⟨w,p,b,y,a,(patch_mem σ y).mpr ⟨s.1,v⟩,l.trans_eq j.symm⟩

theorem recover_parity (D : ℝ) (e : 0 < ε) :
    ∀ᶠ x in lateBoxes, ∀ w : ℕ, (2*(w:ℝ))^2 ≤ D*stamp x.1 → M.freeAt i w ε x →
    ∃ r, w ≤ r ∧ 2*(r-w) ≤ M.travel ε x.1 ∧ M.oddAt i r (ε/64) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have s : (Equiv.swap timeAxis i.val).symm timeAxis ≠ timeAxis := by
    simpa using side_iff.mp i.property
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [M.travel_room D ε,vis,M.endpoint_small i.property e,
    M.one_step_small i.property e,M.unitLoss_pos i.property] with x room u endpt step pos
  rintro w wh ⟨y,a,read,score'⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let T := half C x.2.2 m
  let N := M.travel ε x.1
  let f := M.singleInsertion x.2 x.1
  let z := M.gridStep x.2 i.property 1
  let z' := M.gridStep x.2 i.property N
  let F := SideMirror.gradient f z
  let P := rp C.haar (C.beta x.2.2 m) (l := C.period m * C.denominator x.2.2)
  have vf : InSlab T f := fun _ _ t => u _ _ (t.mono subset_union_left)
  have vz (v : Offset _) : InSlab T (moved f v) :=
    fun _ _ t => u _ _ fun _ k => t (Or.inl (inside v k))
  have eq : moved F z = moved f z - moved f (twiceOffset z) := by
    rw [← moved_twice]; rfl
  have v : InSlab T (f-copiesAt z f N) := by
    rw [M.grid_copies]
    exact vf.sub (vz z')
  have j : InSlab T (moved F z-F) := by
    rw [eq]
    exact ((vz z).sub (vz _)).sub (vf.sub (vz z))
  have short : 16*P (f-copiesAt z f N) (f-copiesAt z f N) ≤
      (N:ℝ)^2*(ε*(2*M.unitLoss i.val x)) := by
    have b : P (f-copiesAt z f N) (f-copiesAt z f N) = 2*M.rawReading x.2 x.1 i.val N := by
      rw [M.grid_copies,M.raw_formula x.2 i.property]
      exact change_sq _ _ _ _
    rw [b]
    dsimp only [N]
    linarith only [endpt]
  have drift : 16*P (moved F z-F) (moved F z-F) ≤ ε*(2*M.unitLoss i.val x) := by
    have b : P (moved F z-F) (moved F z-F) = 2*M.unitBend i.val x := by
      have k := M.raw_formula x.2 i.property x.1 1
      have t := M.raw_formula x.2 i.property x.1 (2*1)
      rw [M.grid_twice] at t
      norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at k t
      rw [unitBend,unitLoss,k,t]
      exact gradient_change _ _ _ _
    rw [b]
    linarith only [step]
  obtain ⟨r,q,t,b⟩ := parity_recovery _ y C.haar (C.beta x.2.2 m) z
    (even_period M.data.trajectory _ _) (M.unit_grid x.2 i.property) s (M.travel_pos e x.1)
    (room w wh) read v j (mul_nonneg e.le (mul_nonneg (by norm_num) pos.le)) score' short drift
  refine ⟨r,q,t,y,?_⟩
  rw [show ε/64*(2*M.unitLoss i.val x) = ε*(2*M.unitLoss i.val x)/64 by ring]
  exact b

def enlarged (D ε : ℝ) :=
  2*D + 2*(Real.sqrt (32/(ε*M.energyRate))+1)^2

theorem recover_root (D : ℝ) (e : 0 < ε) (p : 0 < M.energyRate) :
    ∀ᶠ x in lateBoxes, M.unrestricted i D ε x →
      M.captured i.property (M.enlarged D ε) (ε/64) x := by
  filter_upwards [M.recover_parity i D e] with x k
  rintro ⟨w,u,b,a⟩
  obtain ⟨r,q,t,y⟩ := k w b a
  refine ⟨r,u.trans_le q,?_,y⟩
  have h : 2*(r:ℝ) ≤ 2*(w:ℝ) + M.travel ε x.1 := by
    exact_mod_cast (show 2*r ≤ 2*w + M.travel ε x.1 by omega)
  have l := pow_le_pow_left₀ (Nat.cast_nonneg _) (M.travel_root e p x.1) 2
  rw [mul_pow,Real.sq_sqrt (stamp_pos _).le] at l
  apply (pow_le_pow_left₀ (by positivity) h 2).trans
  unfold enlarged
  linarith only [b,l,sq_nonneg (2*(w:ℝ)-(M.travel ε x.1:ℝ))]

theorem unsigned_iff :
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ↔
    (0 < M.energyRate ∧ ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
      ∃ᶠ x in lateBoxes, M.unrestricted i D ε x) := by
  constructor
  · rintro ⟨D,ε,d,e,h⟩
    have c := WallVisibility.constant_pos d ε
    have p := M.visibility_rate i c (h.mono (fun _ => WallVisibility.fixed d e))
    exact ⟨lt_of_lt_of_le (by positivity) p,D,ε,d,e,
      ((M.late_capture i D ε).mp h).mono fun _ => M.forget_parity i⟩
  rintro ⟨p,D,ε,d,e,h⟩
  exact ⟨M.enlarged D ε,ε/64,by unfold enlarged; positivity,by positivity,
    (M.late_capture i _ _).mpr ((h.and_eventually (M.recover_root i D e p)).mono
      fun _ u => u.2 u.1)⟩

end MatchedModel

def UnsignedLocalization :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, 0 < M.energyRate ∧
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in MatchedModel.lateBoxes, M.unrestricted i D ε x

theorem unsigned_localization : WilsonLocalization ↔ UnsignedLocalization :=
  forall_congr' fun _ => exists_congr fun M => exists_congr fun i => M.unsigned_iff i

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.freeAt
#print axioms WilsonPublicCheck.MatchedModel.oddAt
#print axioms WilsonPublicCheck.MatchedModel.unrestricted
#print axioms WilsonPublicCheck.MatchedModel.forget_parity
#print axioms WilsonPublicCheck.MatchedModel.recover_parity
#print axioms WilsonPublicCheck.MatchedModel.enlarged
#print axioms WilsonPublicCheck.MatchedModel.recover_root
#print axioms WilsonPublicCheck.MatchedModel.unsigned_iff
#print axioms WilsonPublicCheck.UnsignedLocalization
#print axioms WilsonPublicCheck.unsigned_localization
