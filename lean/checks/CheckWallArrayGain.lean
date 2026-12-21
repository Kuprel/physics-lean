import checks.CheckWallPacking
import math.WallGain

/-!
# Odd arrays in the Wilson pairing

Put a copy of a single odd detector in each of N adjacent slabs.
Reflection about the common center reverses the order of the copies
and negates every term. Their pairings off the diagonal are nonpositive.
Both the score gain and the squared cost for the unit translation of
the target refer to the original Wilson density in a single box.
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

variable {g : GaugeGroup} {l : ℕ+} {T N L w R : ℕ}
  {a f : C(Configuration g l,ℂ)}

def chain (N L : ℕ) (a : C(Configuration g l,ℂ)) :=
  ∑ i : Fin N, later (2*i.val*L) a

theorem reverse_term (p : OddBlock L a) (i : Fin N) (U : Configuration g l) :
    later (2*i.val*L) a (timeMirrorLinks (advance g l (2*(N*L)) U)) =
    -later (2*i.rev.val*L) a U := by
  have e : 2*(N*L) = 2*i.val*L + (2*L + 2*i.rev.val*L) := by
    rw [← Nat.mul_assoc,← Nat.add_mul,← Nat.add_mul]
    congr 1
    simp only [Fin.val_rev]
    omega
  change a (advance g l (2*i.val*L) (timeMirrorLinks (advance g l (2*(N*L)) U))) =
    -a (advance g l (2*i.rev.val*L) U)
  rw [e,← advance_add,advance_mirror,← advance_add,p.2]

theorem chain_odd (p : OddBlock L a) (r : 2*(N*L) < l.val) :
    OddBlock (N*L) (chain N L a) := by
  constructor
  · have v (i : Fin N) : InSlab (2*(N*L)) (later (2*i.val*L) a) := by
      apply Rectangle.later_in r _ p.1
      rw [← Nat.add_mul,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    intro U V e
    simp only [chain,ContinuousMap.sum_apply,fun i => v i U V e]
  intro U
  simp only [chain,ContinuousMap.sum_apply,reverse_term p,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm (fun i : Fin N => later (2*i.val*L) a U))

theorem scale_odd (p : OddBlock L a) (c : ℝ) : OddBlock L (c • a) := by
  refine ⟨in_scale p.1 _,?_⟩
  intro U
  simp only [ContinuousMap.smul_apply,p.2,smul_neg]

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l)

theorem chain_cost (A : Fin N → C(Configuration g l,ℂ))
    (h : ∀ i j, i ≠ j → rp ν β (A i) (A j) ≤ 0) :
    rp ν β (∑ i, A i) (∑ i, A i) ≤ ∑ i, rp ν β (A i) (A i) := by
  rw [rp_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [rp,reflect_swap ν l β (A i)]
  change rp ν β (∑ j, A j) (A i) ≤ _
  rw [rp_sum]
  calc
    _ ≤ ∑ j : Fin N, if j = i then rp ν β (A i) (A i) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · subst j; exact le_rfl
      · exact h _ _ ‹_›
    _ = _ := by simp

theorem chain_score (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f)
    (d : InSlab T (moved f z)) (n : 0 < N) (p : 0 < w)
    (pair : ∀ i j : Fin N, i ≠ j →
      rp ν β (copiesAt z a (i.val*w)) (copiesAt z a (j.val*w)) ≤ 0) :
    let G := ∑ i : Fin N, copiesAt z a (i.val*w)
    (N:ℝ)*score (wilsonLaw g l β ν) f a ≤
      2*score (wilsonLaw g l β ν) f ((1/2:ℝ) • G) +
      2*((N:ℝ)*w)^2*rp ν β (moved f z-f) (moved f z-f) := by
  intro G
  let A (i : Fin N) := copiesAt z a (i.val*w)
  have m : OnWalls T ((1/2:ℝ) • G) := by
    intro U V b
    simp only [G,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      fun k => copies_wall z u k U V b]
  rw [score,wall_rp ν β h u,wall_rp ν β h u]
  refine WallGain.accumulated (fun k => rp ν β (copiesAt z a k) f) n p
    (reflection_positive ν β h _ (in_half u)) ?_ ?_
  · intro k j r _
    apply packing_step ν β z h u v d
    intro i m ne
    exact pair (Fin.castLE j i) (Fin.castLE j m)
      (fun eq => ne (Fin.ext (congrArg (fun q : Fin N => q.val) eq)))
  have cost := chain_cost ν β A pair
  simp only [A,copies_square,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
  have eq : rp ν β G f = ∑ i : Fin N, rp ν β (copiesAt z a (i.val*w)) f := rp_sum ν β A f
  change rp ν β G G ≤ _ at cost
  rw [score,wall_rp ν β h m,wall_rp ν β h m,← eq]
  unfold rp at *
  rw [scale_left,scale_left,scale_right]
  linarith only [cost]

theorem odd_gain (σ : Equiv.Perm Axis) (y : Site l) (h : l.val = 2*T)
    (e : z.val = sites σ l (jump l R)) (n : 0 < N) (q : 0 < w)
    (r : N*(w*R) ≤ T) (r' : 2*(N*(w*R)) < l.val)
    (v : InSlab T f) (d : InSlab T (moved f z)) :
    (N:ℝ)*oddScore ν β (w*R) σ y T f ≤ 2*oddScore ν β ((N*w)*R) σ y T f +
      2*((N:ℝ)*(2*w))^2*rp ν β (moved f z-f) (moved f z-f) := by
  obtain ⟨a,p,u,s⟩ := (block_best ν β (w*R) σ y T f).1
  let A := a.comp (frame σ g y)
  let B (i : Fin N) := copiesAt z A (i.val*(2*w))
  have eq (i : Fin N) : B i = (later (2*i.val*(w*R)) a).comp (frame σ g y) := by
    unfold B A
    rw [moved_copies σ y z e,show i.val*(2*w)*R = 2*i.val*(w*R) by ring]
  have sg (i k : Fin N) (hik : i < k) : rp ν β (B i) (B k) ≤ 0 := by
    rw [eq,eq]
    apply odd_sign σ y ν β h p (show i.val < k.val from hik)
      (le_trans (Nat.mul_le_mul_right _ k.isLt) r)
    rw [← eq]
    exact copies_wall z u _
  have sign (i k : Fin N) (ne : i ≠ k) : rp ν β (B i) (B k) ≤ 0 := by
    rcases ne.lt_or_gt with b|b
    · exact sg i k b
    rw [rp,reflect_swap]
    exact sg k i b
  have b := chain_score ν β z h u v d n (show 0 < 2*w by positivity) sign
  have t : ((1/2:ℝ) • chain N (w*R) a).comp (frame σ g y) =
      (1/2:ℝ) • (∑ i : Fin N, B i) := by
    simp_rw [eq]
    apply ContinuousMap.ext
    intro U
    simp only [chain,ContinuousMap.comp_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
  have m : OnWalls T (((1/2:ℝ) • chain N (w*R) a).comp (frame σ g y)) := by
    rw [t]
    intro U V k
    simp only [B,A,ContinuousMap.smul_apply,ContinuousMap.sum_apply,fun j => copies_wall z u j U V k]
  have best : score (wilsonLaw g l β ν) f ((1/2:ℝ) • (∑ i : Fin N, B i)) ≤
      oddScore ν β (N*(w*R)) σ y T f :=
    (block_best ν β _ σ y T f).2 ⟨_,scale_odd (chain_odd p r') _,m,by rw [t]⟩
  rw [s,Nat.cast_mul,Nat.cast_ofNat] at b
  rw [Nat.mul_assoc]
  exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left best (by norm_num)) _)

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.chain
#print axioms WilsonPublicCheck.SideMirror.reverse_term
#print axioms WilsonPublicCheck.SideMirror.chain_odd
#print axioms WilsonPublicCheck.SideMirror.scale_odd
#print axioms WilsonPublicCheck.SideMirror.chain_cost
#print axioms WilsonPublicCheck.SideMirror.chain_score
#print axioms WilsonPublicCheck.SideMirror.odd_gain
