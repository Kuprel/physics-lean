import math.WallVisibility
import CheckOddProjectionValues

/-!
# A quadratic translation estimate for the matched Wilson walls

This check needs the separate Wilson definitions and CheckOddProjection.
The positive form is only used on functions on a time half-slab. Distinct
spatial translates of one odd detector have nonpositive pairings.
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

variable {g : GaugeGroup} {l : ℕ+} {T N w R : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable (z : Offset l) {a f : C(Configuration g l,ℂ)}

theorem simultaneously (a : C(Configuration g l,ℂ)) (r s j : ℕ) :
    rp ν β (copiesAt z a (r+j)) (copiesAt z a (s+j)) =
      rp ν β (copiesAt z a r) (copiesAt z a s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,Nat.add_succ,copiesAt,copiesAt,moved_pair,ih]

theorem packing_step (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (d : InSlab T (moved f z)) (w m j : ℕ) (c : ℝ)
    (pair : ∀ i k : Fin m, i ≠ k →
      rp ν β (copiesAt z a (i.val*w)) (copiesAt z a (k.val*w)) ≤ 0) :
    4*c*(∑ i : Fin m, (rp ν β (copiesAt z a (i.val*w+j)) f -
        rp ν β (copiesAt z a (i.val*w+j+1)) f)) ≤
      4*c^2*rp ν β (moved f z-f) (moved f z-f) + m*rp ν β a a := by
  let G (i : Fin m) := copiesAt z a (i.val*w+j+1)
  have sign (i k : Fin m) (ne : i ≠ k) : rp ν β (G i) (G k) ≤ 0 := by
    unfold G
    rw [Nat.add_assoc,Nat.add_assoc,simultaneously ν β z]
    exact pair i k ne
  have s := sum_overlap ν β h (in_scale (d.sub v) c) G (fun _ => copies_wall z u _) sign
  have step (i : Fin m) :
      rp ν β (G i) (c • (moved f z-f)) = c * (rp ν β (copiesAt z a (i.val*w+j)) f -
        rp ν β (copiesAt z a (i.val*w+j+1)) f) := by
    have e : rp ν β (G i) (moved f z) = rp ν β (copiesAt z a (i.val*w+j)) f :=
      moved_pair ν β z _ f
    unfold rp at *
    rw [scale_right,sub_right,e]
  have norm (i : Fin m) : rp ν β (G i) (G i) = rp ν β a a := copies_square ν β z a _
  simp only [step,norm,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at s
  unfold rp at s ⊢
  rw [scale_left,scale_right] at s
  linarith only [s]

theorem quadratic_spread (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (d : InSlab T (moved f z)) (p : 0 < N) (q : 0 < w)
    (pair : ∀ i j : Fin N, i ≠ j →
      rp ν β (copiesAt z a (i.val*w)) (copiesAt z a (j.val*w)) ≤ 0)
    (good : 4*rp ν β f f ≤ (N:ℝ)*score (wilsonLaw g l β ν) f a) :
    rp ν β f f ≤ ((N:ℝ)*w)^2 * rp ν β (moved f z-f) (moved f z-f) := by
  let B := fun i : Fin N => copiesAt z a (i.val*w)
  have direct := sum_overlap ν β h v B (fun _ => copies_wall z u _) pair
  simp only [B,copies_square,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    at direct
  rw [score,wall_rp ν β h u,wall_rp ν β h u] at good
  refine DetectorPacking.spread (fun k => rp ν β (copiesAt z a k) f) p q
    (reflection_positive ν β h _ (in_half u)) direct ?_ good
  intro m hm j _
  apply packing_step ν β z h u v d
  intro i k ne
  exact pair (Fin.castLE hm i) (Fin.castLE hm k)
    (fun eq => ne (Fin.ext (congrArg (fun q : Fin N => q.val) eq)))

theorem quadratic_odd (σ : Equiv.Perm Axis) (y : Site l) (h : l.val = 2*T)
    (e : z.val = sites σ l (jump l R)) (p : OddBlock (w*R) a)
    (u : OnWalls T (a.comp (frame σ g y))) (b : 0 < N) (q : 0 < w)
    (r : N*(w*R) ≤ T) (v : InSlab T f) (d : InSlab T (moved f z))
    (good : 4*rp ν β f f ≤ (N:ℝ)*score (wilsonLaw g l β ν) f (a.comp (frame σ g y))) :
    rp ν β f f ≤ ((N:ℝ)*(2*w))^2 * rp ν β (moved f z-f) (moved f z-f) := by
  let A := a.comp (frame σ g y)
  have eq (i : Fin N) : copiesAt z A (i.val*(2*w)) =
      (later (2*i.val*(w*R)) a).comp (frame σ g y) := by
    unfold A
    rw [moved_copies σ y z e,show i.val*(2*w)*R = 2*i.val*(w*R) by ring]
  have sg (i k : Fin N) (hik : i < k) :
      rp ν β (copiesAt z A (i.val*(2*w))) (copiesAt z A (k.val*(2*w))) ≤ 0 := by
    rw [eq,eq]
    apply odd_sign σ y ν β h p (show i.val < k.val from hik)
      (le_trans (Nat.mul_le_mul_right _ k.isLt) r)
    rw [← eq]
    exact copies_wall z u _
  rw [show 2*(w:ℝ) = ((2*w:ℕ):ℝ) by push_cast; rfl]
  refine quadratic_spread ν β z h u v d b (by positivity) ?_ good
  intro i k ne
  rcases ne.lt_or_gt with hlt|hgt
  · exact sg i k hlt
  rw [rp,reflect_swap]
  exact sg k i hgt

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.simultaneously
#print axioms WilsonPublicCheck.SideMirror.packing_step
#print axioms WilsonPublicCheck.SideMirror.quadratic_spread
#print axioms WilsonPublicCheck.SideMirror.quadratic_odd
