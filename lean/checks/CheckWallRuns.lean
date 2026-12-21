import checks.CheckWallTelescope
import math.WallRun

/-!
# Accumulating consecutive copies without a parity condition

The only detector estimate used here is a second moment bound for
successive sums. It is imposed on prefixes at the original position.
Translation invariance gives the bound at every other position.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+} {T N w : ℕ} {P B t D : ℝ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {a f : C(Configuration g l,ℂ)}

def bundle (a : C(Configuration g l,ℂ)) (w k : ℕ) :=
  ∑ i : Fin k, copiesAt z a (i.val*w)

theorem bundle_wall (u : OnWalls T a) (w k : ℕ) : OnWalls T (bundle z a w k) := by
  intro U V e
  simp only [bundle,ContinuousMap.sum_apply,fun i => copies_wall z u i U V e]

theorem shift_bundle (a : C(Configuration g l,ℂ)) (w k j : ℕ) :
    copiesAt z (bundle z a w k) j = ∑ i : Fin k, copiesAt z a (i.val*w+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [copiesAt,ih]
    apply ContinuousMap.ext
    intro U
    simp only [copiesAt,moved,ContinuousMap.comp_apply,ContinuousMap.sum_apply]
    rfl

omit [ν.IsHaarMeasure] in
theorem bundle_response (a f : C(Configuration g l,ℂ)) (w k j : ℕ) :
    rp ν β (copiesAt z (bundle z a w k) (j*w)) f =
      WallRun.block (fun i => rp ν β (copiesAt z a (i*w)) f) k j := by
  rw [shift_bundle,rp_sum,WallRun.block]
  simp only [Nat.add_mul,add_comm (j*w)]
  exact Fin.sum_univ_eq_sum_range (fun i => rp ν β (copiesAt z a (i*w+j*w)) f) k

theorem prefix_close (h : l.val = 2*T) (u : OnWalls T a)
    (v : InSlab T (moved f z-f)) (p : 0 < w) (x : 0 ≤ D)
    (k : ℕ) (d : rp ν β (bundle z a w k) (bundle z a w k) ≤ k*D) :
    8*(rp ν β a f - rp ν β (copiesAt z a (k*w)) f) ≤
      D+16*k*(w:ℝ)^2*rp ν β (moved f z-f) (moved f z-f) := by
  by_cases b : k = 0
  · simpa only [b,zero_mul,Nat.cast_zero,mul_zero,copiesAt,sub_self,add_zero] using x
  have kp := Nat.pos_of_ne_zero b
  let c := 4*(k:ℝ)*w
  let F (i : ℕ) := rp ν β (copiesAt z a i) f
  have step (j : ℕ) : 2*c*(∑ i : Fin k, (F (i.val*w+j)-F (i.val*w+j+1))) ≤
      k*D + c^2*rp ν β (moved f z-f) (moved f z-f) := by
    have y := pair_control ν β h (copies_wall z (bundle_wall z u w k) (j+1)) v c
    rw [copies_square] at y
    have t : rp ν β (copiesAt z (bundle z a w k) (j+1)) (moved f z-f) =
        ∑ i : Fin k, (F (i.val*w+j)-F (i.val*w+j+1)) := by
      rw [shift_bundle,rp_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have e : rp ν β (copiesAt z a (i.val*w+j+1)) (moved f z) = F (i.val*w+j) :=
        moved_pair ν β z _ f
      rw [Nat.add_succ]
      unfold F rp at *
      rw [sub_right,e]
    rw [t] at y
    exact y.trans (add_le_add_left d _)
  have j := Finset.sum_le_sum (s := Finset.range w) (fun i _ => step i)
  rw [← Finset.mul_sum,DetectorPacking.offsets,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at j
  dsimp only [c,F,copiesAt] at j
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)*w by positivity)
  linarith only [j]

theorem choose_bundle (h : l.val = 2*T) (u : OnWalls T a)
    (v : InSlab T f) (d : InSlab T (moved f z-f))
    (n : 0 < N) (w' : 0 < w) (p : 0 < P) (b : 0 < B) (s : 0 < t)
    (good : 0 < rp ν β f f) (m : ((N:ℝ)*w)^2 ≤ P*t)
    (q : t*rp ν β (moved f z-f) (moved f z-f) ≤ B*rp ν β f f)
    (x : 0 ≤ D) (base : 4*rp ν β f f ≤ (N:ℝ)*(2*rp ν β a f-D))
    (cost : ∀ k ≤ N, rp ν β (bundle z a w k) (bundle z a w k) ≤ k*D) :
    ∃ k, 0 < k ∧ k ≤ N ∧ ∃ j < N, WallRun.ratio B P*rp ν β f f/4 ≤
      2*(1/4:ℝ)*(rp ν β (bundle z a w k) f - rp ν β (copiesAt z (bundle z a w k) (j*w)) f) -
        (1/4:ℝ)^2*rp ν β (bundle z a w k) (bundle z a w k) := by
  let A (i : ℕ) := rp ν β (copiesAt z a (i*w)) f
  have avg (i : ℕ) : 4*WallRun.block A N i ≤ 4*rp ν β f f+N*D := by
    have y := pair_control ν β h (copies_wall z (bundle_wall z u w N) (i*w)) v 2
    rw [copies_square,bundle_response] at y
    unfold A
    linarith only [y,cost N le_rfl]
  have close (i : ℕ) (l : i ≤ N) : 8*(A 0-A i) ≤
      D+16*i*(w:ℝ)^2*rp ν β (moved f z-f) (moved f z-f) := by
    simpa only [A,zero_mul,copiesAt] using prefix_close ν β z h u d w' x i (cost i l)
  have t0 : A 0 = rp ν β a f := by simp only [A,zero_mul,copiesAt]
  rw [← t0] at base
  obtain ⟨k,r,o,j,y,z'⟩ := WallRun.translate A n b p s good m q base close avg
  refine ⟨k,r,o,j,y,?_⟩
  have e := bundle_response ν β z a f w k 0
  rw [zero_mul,copiesAt] at e
  rw [e,bundle_response]
  exact z'.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (cost k o) (sq_nonneg _)) _)

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.bundle
#print axioms WilsonPublicCheck.SideMirror.bundle_wall
#print axioms WilsonPublicCheck.SideMirror.shift_bundle
#print axioms WilsonPublicCheck.SideMirror.bundle_response
#print axioms WilsonPublicCheck.SideMirror.prefix_close
#print axioms WilsonPublicCheck.SideMirror.choose_bundle
