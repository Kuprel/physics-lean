import checks.CheckWallPacking
import math.WallBessel

/-!
# One-sided Bessel estimate and translation costs for Wilson walls

All inner products use the actual reflected Wilson measure. The
detector weights are nonnegative, so off-diagonal correlations of
disjoint odd blocks need only their sign.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallBessel
variable {g : GaugeGroup} {l : ℕ+} {T N : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {f a : C(Configuration g l,ℂ)}

theorem half_move (v : InSlab T f) : InSlab T (moved f z) := by
  intro U V e
  apply v
  intro i u
  apply e (x:=slide z.val i)
  rcases u with p|p
  · exact Or.inl (inside z p)
  right
  simpa only [walls,mem_ofPred_eq,height,slide,Equiv.coe_fn_mk,Pi.add_apply,
    z.property,add_zero] using p

theorem half_copies (v : InSlab T f) (k : ℕ) : InSlab T (copiesAt z f k) := by
  induction k with
  | zero => exact v
  | succ k ih => exact half_move z ih

theorem bessel_plus (h : l.val = 2*T) (v : InSlab T f) (A : Fin N → C(Configuration g l,ℂ))
    (w : ∀ i, OnWalls T (A i)) (o : ∀ i j, i ≠ j → rp ν β (A i) (A j) ≤ 0)
    {b : ℝ} (p : 0 ≤ b) (d : ∀ i, rp ν β (A i) (A i) = b) :
    (∑ i, (pos (rp ν β (A i) f))^2) ≤ b * rp ν β f f := by
  refine bessel (fun i => rp ν β (A i) f) p ?_
  intro c u
  let B := fun i => c i • A i
  have y : ∀ i, OnWalls T (B i) := by
    intro i U V e
    simp only [B,ContinuousMap.smul_apply,w i U V e]
  have t : ∀ i j, i ≠ j → rp ν β (B i) (B j) ≤ 0 := by
    intro i j ne
    unfold B rp
    rw [scale_left,scale_right]
    exact mul_nonpos_of_nonneg_of_nonpos (u i) (mul_nonpos_of_nonneg_of_nonpos (u j) (o i j ne))
  have q := sum_overlap ν β h v B y t
  unfold rp at d ⊢
  simpa only [B,rp,scale_left,scale_right,d,sq,mul_assoc] using q

theorem three_cost (h : l.val = 2*T) {b c : C(Configuration g l,ℂ)}
    (x : InSlab T a) (y : InSlab T b) (u : InSlab T c) (k : ℝ) :
    k*rp ν β (c-a) (c-a) ≤
      (k+1)*rp ν β (b-a) (b-a) + k*(k+1)*rp ν β (c-b) (c-b) := by
  have w := reflection_positive ν β h _ ((y.sub x).sub (in_scale (u.sub y) k))
  unfold rp
  simp only [sub_left,sub_right,scale_left,scale_right] at w ⊢
  linarith only [w]

theorem shift_cost (h : l.val = 2*T) (v : InSlab T f) {k : ℕ} (p : 0 < k) :
    rp ν β (copiesAt z f k - f) (copiesAt z f k - f) ≤
      (k:ℝ)^2*rp ν β (moved f z-f) (moved f z-f) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst k
      simp [copiesAt]
    have t : 0 < k := Nat.pos_of_ne_zero e
    have b := three_cost ν β h v (half_copies z v k) (half_copies z v (k+1)) k
    have r : copiesAt z f (k+1) - copiesAt z f k = copiesAt z (moved f z-f) k := by
      clear b ih t e p
      induction k with
      | zero => rfl
      | succ k ih =>
        exact congrArg (fun u => moved u z) ih
    rw [r,copies_square] at b
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
    push_cast
    linarith only [b,mul_le_mul_of_nonneg_left (ih t) (by positivity : 0 ≤ (k:ℝ)+1)]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.half_move
#print axioms WilsonPublicCheck.SideMirror.half_copies
#print axioms WilsonPublicCheck.SideMirror.bessel_plus
#print axioms WilsonPublicCheck.SideMirror.three_cost
#print axioms WilsonPublicCheck.SideMirror.shift_cost
