import CheckThreeReadings
import CheckPlaneSteps

/-!
# A detector and its spatial translates

N translates with nonpositive pairwise correlations cannot all
predict a nearly translation-invariant vector well. Quantify the
change of overlap by the cost of one step, then add all the
detectors before applying time reflection positivity.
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
open Spatial
attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} {T N w : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable (z : Offset l)

def copiesAt (z : Offset l) (a : C(Configuration g l,ℂ)) : ℕ → C(Configuration g l,ℂ)
  | 0 => a
  | k+1 => moved (copiesAt z a k) z


theorem moved_wall {a : C(Configuration g l,ℂ)} (v : OnWalls T a) :
    OnWalls T (moved a z) := by
  intro U V h
  apply v
  intro i j
  apply h (x:=slide z.val i)
  simpa only [walls,mem_ofPred_eq,height,slide,Equiv.coe_fn_mk,Pi.add_apply,
    z.property,add_zero] using j

theorem copies_wall {a : C(Configuration g l,ℂ)} (v : OnWalls T a) (k : ℕ) :
    OnWalls T (copiesAt z a k) := by
  induction k with
  | zero => exact v
  | succ k ih => exact moved_wall z ih

theorem moved_pair (f a : C(Configuration g l,ℂ)) :
    rp ν β (moved f z) (moved a z) = rp ν β f a := by
  have e : moved (f-a) z = moved f z - moved a z := rfl
  have eq (j : C(Configuration g l,ℂ)) : rp ν β (moved j z) (moved j z) = rp ν β j j :=
    Spatial.translated_norm ν β z j
  have k := eq (f-a)
  have x := eq f
  have y := eq a
  rw [e] at k
  unfold rp at *
  rw [sub_left,sub_right,sub_right,sub_left,sub_right,sub_right,x,y,
    reflect_swap ν l β (moved a z) (moved f z),reflect_swap ν l β a f] at k
  linarith only [k]

theorem copies_square (a : C(Configuration g l,ℂ)) (k : ℕ) :
    rp ν β (copiesAt z a k) (copiesAt z a k) = rp ν β a a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copiesAt,moved_pair,ih]

variable {a f : C(Configuration g l,ℂ)}

theorem drift (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (d : InSlab T (moved f z)) {W k : ℕ} (p : 0 < W) (b : k ≤ W) :
    4*(rp ν β a f - rp ν β (copiesAt z a k) f) ≤ rp ν β a a +
      4*(W:ℝ)^2*rp ν β (moved f z-f) (moved f z-f) := by
  let P := rp ν β (l:=l)
  let B := fun i => copiesAt z a i
  let E := moved f z - f
  let C := P a a + 4*(W:ℝ)^2*P E E
  have c : 0 ≤ C := add_nonneg (reflection_positive ν β h _ (in_half u))
    (mul_nonneg (by positivity) (reflection_positive ν β h _ (d.sub v)))
  have step (i : ℕ) : 4*(W:ℝ)*(P (B i) f-P (B (i+1)) f) ≤ C := by
    have y := reflection_positive ν β h _
      ((in_half (copies_wall z u (i+1))).sub (in_scale (d.sub v) (2*(W:ℝ))))
    have j : P (B (i+1)) (moved f z) = P (B i) f := moved_pair ν β z (B i) f
    have r := copies_square ν β z a (i+1)
    change 0 ≤ P (B (i+1)- (2*(W:ℝ)) • E) (B (i+1)- (2*(W:ℝ)) • E) at y
    dsimp only [C,P,E,B,rp] at y j r ⊢
    rw [sub_left,sub_right,sub_right,scale_left,scale_right,scale_left,
      scale_right,reflect_swap ν l β (moved f z - f),sub_right] at y
    rw [j,r] at y
    linarith only [y]
  have all (i : ℕ) : 4*(W:ℝ)*(P a f - P (B i) f) ≤ i*C := by
    induction i with
    | zero => simp [B,copiesAt]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih,step i]
  apply le_of_mul_le_mul_left _ (show 0 < (W:ℝ) by positivity)
  change (W:ℝ)*(4*(P a f - P (B k) f)) ≤ (W:ℝ)*C
  linarith only [all k,mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ W by exact_mod_cast b) c]


theorem sum_overlap (h : l.val = 2*T) (v : InSlab T f)
    (B : Fin N → C(Configuration g l,ℂ)) (u : ∀ i, OnWalls T (B i))
    (pair : ∀ i j, i ≠ j → rp ν β (B i) (B j) ≤ 0) :
    4 * ∑ i, rp ν β (B i) f ≤ 4*rp ν β f f + ∑ i, rp ν β (B i) (B i) := by
  let G := ∑ i, B i
  have e : InSlab T G := by
    intro U V p
    simp only [G,ContinuousMap.sum_apply,fun i => in_half (u i) U V p]
  have y : rp ν β G G ≤ ∑ i, rp ν β (B i) (B i) := by
    rw [show rp ν β G G = ∑ i, rp ν β (B i) G from rp_sum ν β B G]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rp,reflect_swap ν l β (B i) G]
    change rp ν β G (B i) ≤ _
    rw [show rp ν β G (B i) = ∑ j, rp ν β (B j) (B i) from rp_sum ν β B (B i)]
    calc
      _ ≤ ∑ j : Fin N, if j = i then rp ν β (B i) (B i) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        split
        · subst j; exact le_rfl
        · exact pair _ _ ‹_›
      _ = _ := by simp
  have k := reflection_positive ν β h _ ((in_scale v 2).sub e)
  have j : rp ν β G f = ∑ i, rp ν β (B i) f := rp_sum ν β B f
  unfold rp at *
  rw [sub_left,sub_right,sub_right,scale_left,scale_right,scale_left,scale_right,
    reflect_swap ν l β f G] at k
  linarith only [k,y,j]

theorem spread_bound (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (d : InSlab T (moved f z)) (p : 0 < N) (q : 0 < w)
    (pair : ∀ i j : Fin N, i ≠ j →
      rp ν β (copiesAt z a (i.val*w)) (copiesAt z a (j.val*w)) ≤ 0)
    (good : 4*rp ν β f f ≤ (N:ℝ)*score (wilsonLaw g l β ν) f a) :
    rp ν β f f ≤ (N:ℝ)^3 * (w:ℝ)^2 * rp ν β (moved f z-f) (moved f z-f) := by
  let B := fun i : Fin N => copiesAt z a (i.val*w)
  have j := sum_overlap ν β h v B (fun i => copies_wall z u _) pair
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    drift ν β z h u v d (mul_pos p q) (Nat.mul_le_mul_right w (Fin.isLt (i : Fin N)).le))
  simp only [B,copies_square,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at j
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at r
  rw [score,wall_rp ν β h u,wall_rp ν β h u] at good
  linarith only [j,r,good]

end SideMirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.spread_bound
