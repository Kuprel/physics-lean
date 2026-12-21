import checks.CheckWallRows
import checks.CheckWallAmplify

/-!
# The row criterion for odd-wall localization

At one position take a detector a on a slab of width W. Let A be its
overlap with the unit difference, B its second moment, S the second
moment of a row of N copies, and V the reflection norm squared. The
test is N(2A−B)−S ≥ 4V with NW bounded by a constant times √t.
The integer N may vary even at fixed physical time and period.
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

def rowTest (P : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ N w : ℕ, 0 < N ∧ 0 < w ∧ ((N:ℝ)*(2*w))^2 ≤ P*stamp x.1 ∧
    ∃ y a, Reads (patch σ y (w*R) T) a ∧
      4*(2*M.unitLoss i.val x) ≤ rowScore σ y C.haar (C.beta b.2 m) N (w*R) F a

variable {B P D ε : ℝ} {N : ℕ}

theorem capture_from_row (p : 0 < P) (b : 27/5*M.energyRate < B) :
    ∀ᶠ x in lateBoxes, M.rowTest i P x →
      M.captured i.property (4*P) (WallRun.ratio B P/64) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have bp : 0 < B := by linarith only [b,M.energyRate_nonneg]
  have s : (Equiv.swap timeAxis i.val).symm timeAxis ≠ timeAxis := by
    simpa using side_iff.mp i.property
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [M.unitLoss_pos i.property,M.block_room 2 P,M.bend_upper i b,vis] with x pos room ub h
  rintro ⟨n,w,a,q,span,y,u,read,gain⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let R := (C.denominator x.2.2).val
  let T := half C x.2.2 m
  let z := M.gridStep x.2 i.property 1
  let f := M.singleInsertion x.2 x.1
  let F := SideMirror.gradient f z
  let σ := Equiv.swap timeAxis i.val
  let J := rp C.haar (C.beta x.2.2 m) (l := C.period m * C.denominator x.2.2)
  have r : 2*(n*(w*R)) ≤ T := by
    rw [← Nat.mul_assoc n]
    exact room _ (by rwa [Nat.cast_mul,mul_left_comm])
  have vf : InSlab T f := fun _ _ t => h _ _ (t.mono subset_union_left)
  have vz (o : Offset _) : InSlab T (moved f o) :=
    fun _ _ t => h _ _ fun _ j => t (Or.inl (inside o j))
  have j : InSlab T (moved F z-F) := by
    have t : moved F z = moved f z - moved f (twiceOffset z) := by
      rw [← moved_twice]; rfl
    rw [t]
    exact ((vz z).sub (vz _)).sub (vf.sub (vz z))
  have z1 := M.raw_formula x.2 i.property x.1 1
  have z2 := M.raw_formula x.2 i.property x.1 (2*1)
  rw [M.grid_twice] at z2
  norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at z1 z2
  have drift : J (moved F z-F) (moved F z-F) = 2*M.unitBend i.val x := by
    rw [unitBend,unitLoss,z1,z2]
    exact gradient_change _ _ _ _
  have mag : J F F = 2*M.unitLoss i.val x := by
    rw [unitLoss,z1]
    exact change_sq _ _ _ _
  have v : 0 < J F F := mag.symm ▸ mul_pos (by norm_num) pos
  rw [← mag] at ub gain
  rw [← drift] at ub
  obtain ⟨d,l,e,t⟩ := row_yields_odd σ y C.haar (C.beta x.2.2 m) z
    (even_period M.data.trajectory _ _) (M.unit_grid x.2 i.property) s read a q r
    (vf.sub (vz z)) j p bp (stamp_pos _) v span ub gain
  refine ⟨d*w,mul_pos l q,?_,y,?_⟩
  · have c : 2*((d*w:ℕ):ℝ) ≤ 2*((n:ℝ)*(2*w)) := by
      rw [Nat.cast_mul]
      have e' : (d:ℝ) ≤ 2*n := by exact_mod_cast e
      linarith only [mul_le_mul_of_nonneg_right e' (Nat.cast_nonneg (α:=ℝ) w)]
    apply (pow_le_pow_left₀ (by positivity) c 2).trans
    rw [mul_pow]
    linarith only [span]
  rw [← mag]
  exact t

theorem row_from_capture (D ε : ℝ) (n : 0 < N) (e : 8 ≤ (N:ℝ)*ε) :
    ∀ᶠ x in lateBoxes, M.captured i.property D ε x → M.rowTest i ((N:ℝ)^2*D) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [M.block_room N D,M.block_room 2 D,M.unitLoss_pos i.property] with x room cut v
  rintro ⟨w,p,wh,y,gain⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let K := w*(C.denominator x.2.2).val
  let T := half C x.2.2 m
  let σ := Equiv.swap timeAxis i.val
  let F := SideMirror.gradient (M.singleInsertion x.2 x.1) (M.gridStep x.2 i.property 1)
  have ht := even_period M.data.trajectory x.2.2 m
  have sm : 2*K < (C.period m * C.denominator x.2.2).val := by
    have a := (C.period m * C.denominator x.2.2).property
    have b : 2*K ≤ T := cut _ wh
    change (C.period m * C.denominator x.2.2).val = 2*T at ht
    have hp : 0 < 2*T := lt_of_lt_of_eq a ht
    rw [ht]
    exact lt_of_le_of_lt b (by omega)
  obtain ⟨a,s,b,j⟩ := (block_best C.haar (C.beta x.2.2 m) K σ y T F).1
  have read := (patch_mem σ y).mpr ⟨s.1,b⟩
  refine ⟨N,w,n,p,?_,y,(1/2:ℝ) • a,fun U V h => congrArg ((1/2:ℝ) • ·) (read U V h),?_⟩
  · rw [mul_pow,mul_assoc ((N:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left wh (sq_nonneg _)
  apply le_trans _ (odd_row_score σ y C.haar (C.beta x.2.2 m) ht s b (room _ wh) sm)
  rw [j]
  linarith only [mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right e v.le]

theorem rows_iff :
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ↔
      ∃ P : ℝ, 0 < P ∧ ∃ᶠ x in lateBoxes, M.rowTest i P x := by
  constructor
  · rintro ⟨D,ε,d,e,h⟩
    obtain ⟨N,n⟩ := exists_nat_gt (8/ε)
    have q := (div_lt_iff₀ e).mp n
    have p : 0 < N := by exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) n)
    exact ⟨_,mul_pos (by positivity : 0 < (N:ℝ)^2) d,
      (((M.late_capture i _ _).mp h).and_eventually (M.row_from_capture i D ε p q.le)).mono
        fun _ a => a.2 a.1⟩
  rintro ⟨P,p,h⟩
  let B := 27/5*M.energyRate + 1
  have b : 27/5*M.energyRate < B := lt_add_one _
  have a : 0 < B := by linarith only [b,M.energyRate_nonneg]
  have := (WallRun.ratio_bounds a p).1
  exact ⟨4*P,WallRun.ratio B P/64,by positivity,by positivity,(M.late_capture i _ _).mpr
    ((h.and_eventually (M.capture_from_row i p b)).mono fun _ v => v.2 v.1)⟩

end MatchedModel

def RowLocalization :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ P : ℝ, 0 < P ∧
    ∃ᶠ x in MatchedModel.lateBoxes, M.rowTest i P x

theorem row_localization : WilsonLocalization ↔ RowLocalization :=
  forall_congr' fun _ => exists_congr fun M => exists_congr fun i => M.rows_iff i

theorem matched_of_rows (h : RowLocalization) : MatchedGap :=
  matched_of_localization (row_localization.mpr h)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.rowTest
#print axioms WilsonPublicCheck.MatchedModel.capture_from_row
#print axioms WilsonPublicCheck.MatchedModel.row_from_capture
#print axioms WilsonPublicCheck.MatchedModel.rows_iff
#print axioms WilsonPublicCheck.RowLocalization
#print axioms WilsonPublicCheck.row_localization
#print axioms WilsonPublicCheck.matched_of_rows
