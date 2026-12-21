import checks.CheckWallTranslate
import math.WallStride

/-!
# A bound on the score using one row of disjoint translates

The same row tests the target and every weighted difference of the
target with its translate. Even the endpoint estimate uses the
positive part of each overlap only.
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
variable {g : GaugeGroup} {l : ℕ+} {T N W : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {f a : C(Configuration g l,ℂ)}

theorem positive_cost (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (q : 0 < 2*rp ν β a f-rp ν β a a) : 0 < rp ν β a a := by
  have p : 0 ≤ rp ν β a a := reflection_positive ν β h _ (in_half u)
  rcases p.eq_or_lt with e|e
  · have r := bessel_plus ν β h v (fun _ : Fin 1 => a) (fun _ => u)
      (by intro i j ne; exact (ne (Subsingleton.elim i j)).elim) p (fun _ => rfl)
    rw [Fin.sum_univ_one,← e,zero_mul] at r
    have w : 0 < pos (rp ν β a f) := lt_of_lt_of_le (by linarith only [q,p]) (le_pos _)
    exact False.elim ((not_lt_of_ge r) (sq_pos_of_pos w))
  exact e

theorem weighted_cost (W : ℕ) (f : C(Configuration g l,ℂ)) (q : ℝ) :
    rp ν β (copiesAt z f W - q • f) (copiesAt z f W - q • f) =
      (1-q)^2 * rp ν β f f + q * rp ν β (copiesAt z f W-f) (copiesAt z f W-f) := by
  have e := copies_square ν β z f W
  unfold rp at *
  simp only [sub_left,sub_right,scale_left,scale_right,e]
  ring

theorem shift_pair (a f : C(Configuration g l,ℂ)) (m n : ℕ) :
    rp ν β (copiesAt z a (m+n)) (copiesAt z f n) = rp ν β (copiesAt z a m) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,copiesAt,copiesAt,moved_pair,ih]

theorem row_estimate (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (n : 0 < N) (p : 0 < W)
    (pair : ∀ i j : Fin N, i ≠ j →
      rp ν β (copiesAt z a (i.val*W)) (copiesAt z a (j.val*W)) ≤ 0)
    (g₀ : 0 < score (wilsonLaw g l β ν) f a) :
    WallBessel.Limit (rp ν β f f) ((W:ℝ)^2*rp ν β (moved f z-f) (moved f z-f))
      (score (wilsonLaw g l β ν) f a - rp ν β f f/N) := by
  let A := fun i => rp ν β (copiesAt z a (i*W)) f
  let B := fun i : Fin N => copiesAt z a ((i.val+1)*W)
  have o : ∀ i j : Fin N, i ≠ j → rp ν β (B i) (B j) ≤ 0 := by
    intro i j ne
    unfold B
    rw [Nat.succ_mul,Nat.succ_mul,simultaneously]
    exact pair i j ne
  have r : ∀ i, OnWalls T (B i) := fun i => copies_wall z u _
  have s : ∀ i, rp ν β (B i) (B i) = rp ν β a a := fun i => copies_square ν β z a _
  rw [score,wall_rp ν β h u,wall_rp ν β h u] at g₀ ⊢
  have b := positive_cost ν β h u v g₀
  have a₀ : A 0 = rp ν β a f := by simp [A,copiesAt]
  have t : ∑ i : Fin N, (pos (A (i.val+1)))^2 ≤ rp ν β a a * rp ν β f f :=
    bessel_plus ν β h v B r o b.le s
  intro q m lq
  have k := bessel_plus ν β h ((half_copies z v W).sub (in_scale v q)) B r o b.le s
  have e (i : Fin N) : rp ν β (B i) (copiesAt z f W - q • f) =
      A i.val-q*A (i.val+1) := by
    have y : rp ν β (B i) (copiesAt z f W) = A i.val := by
      unfold B A
      rw [Nat.succ_mul]
      exact shift_pair ν β z a f (i.val*W) W
    unfold rp at y ⊢
    rw [sub_right,scale_right,y]
    rfl
  simp only [e] at k
  have w := WallBessel.trial n b m lq t k
  rw [a₀,weighted_cost] at w
  exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (shift_cost ν β z h v p) m))

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.positive_cost
#print axioms WilsonPublicCheck.SideMirror.weighted_cost
#print axioms WilsonPublicCheck.SideMirror.shift_pair
#print axioms WilsonPublicCheck.SideMirror.row_estimate
