import checks.CheckWallArrayGain
import checks.CheckSlabReflection
import math.WallFamily
import math.WallPrefix

/-!
# The first and last second moments control all prefixes

Use the Wilson density in the coordinates of the spatial slab. The
squared norm per copy of the even part is increasing by reflection
positivity. The odd part always costs at most the one-copy norm per
copy. The two parts of every sum are orthogonal by reflection.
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

variable {g : GaugeGroup} {l : ℕ+} {T N L k : ℕ} {a : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def evenPiece (L : ℕ) (a : C(Configuration g l,ℂ)) := a - oddPart L a

theorem even_fixed (L : ℕ) (a : C(Configuration g l,ℂ)) :
    (evenPiece L a).comp (middle L g l) = evenPiece L a := by
  apply ContinuousMap.ext
  intro U
  simp only [evenPiece,ContinuousMap.comp_apply,ContinuousMap.sub_apply,odd_value]
  simp only [oddPart,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.comp_apply]
  module

theorem chain_odd_part (n L : ℕ) (a : C(Configuration g l,ℂ)) :
    chain n L (oddPart L a) = oddPart (n*L) (chain n L a) := by
  have step (i : Fin n) (U : Configuration g l) :
      later (2*i.val*L) a (middle (n*L) g l U) =
        later (2*i.rev.val*L) (a.comp (middle L g l)) U := by
    have e : 2*(n*L) = 2*i.val*L + (2*L + 2*i.rev.val*L) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,← Nat.add_mul]
      congr 1
      simp only [Fin.val_rev]
      omega
    change a (advance g l (2*i.val*L) (timeMirrorLinks (advance g l (2*(n*L)) U))) =
      a (timeMirrorLinks (advance g l (2*L) (advance g l (2*i.rev.val*L) U)))
    rw [e,← advance_add,advance_mirror,← advance_add]
  change chain n L (oddPart L a) = (1/2:ℝ) •
    (chain n L a - (chain n L a).comp (middle (n*L) g l))
  apply ContinuousMap.ext
  intro U
  have h : chain n L a (middle (n*L) g l U) = chain n L (a.comp (middle L g l)) U := by
    simp only [chain,ContinuousMap.sum_apply,step]
    exact Equiv.sum_comp Fin.revPerm fun i : Fin n => later (2*i.val*L) (a.comp (middle L g l)) U
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.comp_apply,h]
  simp only [chain,later,ContinuousMap.sum_apply,ContinuousMap.comp_apply,oddPart,
    ContinuousMap.smul_apply,ContinuousMap.sub_apply]
  rw [← Finset.smul_sum,Finset.sum_sub_distrib]

theorem chain_even_part (n L : ℕ) (a : C(Configuration g l,ℂ)) :
    chain n L (evenPiece L a) = chain n L a - oddPart (n*L) (chain n L a) := by
  rw [← chain_odd_part]
  apply ContinuousMap.ext
  intro U
  simp only [chain,later,ContinuousMap.sum_apply,ContinuousMap.comp_apply,evenPiece,
    ContinuousMap.sub_apply,Finset.sum_sub_distrib]

def chainMoment (a : C(Configuration g l,ℂ)) (L n : ℕ) :=
  moment (wilsonLaw g l β ν) (chain n L a) (chain n L a)

theorem chain_split (a : C(Configuration g l,ℂ)) (L n : ℕ) :
    chainMoment ν β a L n = chainMoment ν β (evenPiece L a) L n +
      chainMoment ν β (oddPart L a) L n := by
  let F := chain n L a
  have k := odd_adjoint ν β (n*L) F F
  have j := odd_adjoint ν β (n*L) F (oddPart (n*L) F)
  rw [odd_fixed _ (odd_value _ _)] at j
  unfold chainMoment
  rw [chain_even_part,chain_odd_part]
  dsimp only [F] at k j
  simp only [moment_id,sub_left,sub_right] at k j ⊢
  linarith only [k,j]

def rowEntry (a : C(Configuration g l,ℂ)) (L i j : ℕ) :=
  moment (wilsonLaw g l β ν) (later (2*i*L) a) (later (2*j*L) a)

omit [ν.IsHaarMeasure] [IsProbabilityMeasure ν] in
theorem row_symmetric (a : C(Configuration g l,ℂ)) (L i j : ℕ) :
    rowEntry ν β a L i j = rowEntry ν β a L j i := WallProjection.symmetry _ _

theorem row_shift (a : C(Configuration g l,ℂ)) (L i j : ℕ) :
    rowEntry ν β a L (i+1) (j+1) = rowEntry ν β a L i j := by
  unfold rowEntry
  rw [show 2*(i+1)*L = 2*i*L+2*L by ring,show 2*(j+1)*L = 2*j*L+2*L by ring,
    ← Rectangle.later_add,← Rectangle.later_add]
  exact moment_map _ (shift_law ν (jump l (2*L)) β) _ _

omit [ν.IsHaarMeasure] in
theorem chain_as_row (a : C(Configuration g l,ℂ)) (L n : ℕ) :
    chainMoment ν β a L n = WallPrefix.cost (rowEntry ν β a L) n := by
  let A (i : Fin n) := later (2*i.val*L) a
  have v := WallFamily.covariance (wilsonLaw g l β ν) (fun _ => 1) A
  have z (i : ℕ) : (∑ j : Fin n, rowEntry ν β a L i j) =
      ∑ j ∈ Finset.range n, rowEntry ν β a L i j := Fin.sum_univ_eq_sum_range _ _
  simp only [WallFamily.combine,one_smul,one_mul] at v
  refine v.trans ?_
  change (∑ i : Fin n, ∑ j : Fin n, rowEntry ν β a L i j) = _
  simp_rw [z]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, rowEntry ν β a L i j) n

omit [ν.IsHaarMeasure] [IsProbabilityMeasure ν] in
theorem chain_single (a : C(Configuration g l,ℂ)) (L : ℕ) :
    chainMoment ν β a L 1 = moment (wilsonLaw g l β ν) a a := by
  simp [chainMoment,chain,Rectangle.later_zero]

theorem row_mirror (h : l.val = 2*T) (p : InSlab (2*L) a)
    (i : ℕ) (q : (i+2)*L ≤ T) :
    0 ≤ moment (wilsonLaw g l β ν) (later (2*(i+1)*L) a) (a.comp (middle L g l)) := by
  let b := later (i*L) a
  let s := i*L+2*L
  have t : T < l.val := by
    have ht : 0 < 2*T := h ▸ (show 0 < l.val from l.property)
    rw [h]; omega
  have m : InSlab T b := Rectangle.later_in t (by rw [Nat.add_mul] at q; omega) p
  have x : later s b = later (2*(i+1)*L) a := by
    rw [show b = later (i*L) a from rfl,Rectangle.later_add,show i*L+s=2*(i+1)*L by unfold s; ring]
  have y : later s (b.comp (reversal g l)) = a.comp (middle L g l) := by
    apply ContinuousMap.ext
    intro U
    change a (advance g l (i*L) (timeMirrorLinks (advance g l (i*L+2*L) U))) =
      a (timeMirrorLinks (advance g l (2*L) U))
    rw [← advance_add,advance_mirror]
  rw [← x,← y]
  exact (reflection_positive ν β h b m).trans_eq
    ((show rp ν β b b = moment (wilsonLaw g l β ν) b (b.comp (reversal g l)) by
      rw [moment_id]; rfl).trans
      (moment_map _ (shift_law ν (jump l s) β) b (b.comp (reversal g l))).symm)

theorem row_even (h : l.val = 2*T) (p : InSlab (2*L) a) (e : 2*L < l.val)
    (i : ℕ) (q : (i+2)*L ≤ T) : 0 ≤ rowEntry ν β (evenPiece L a) L 0 (i+1) := by
  have r : InSlab (2*L) (a.comp (middle L g l)) := SlabReflection.reflects e p
  have v := row_mirror ν β h (p.sub (in_scale (p.sub r) (1/2))) i q
  change 0 ≤ moment _ (later _ (evenPiece L a)) ((evenPiece L a).comp (middle L g l)) at v
  rw [even_fixed] at v
  rw [row_symmetric,rowEntry]
  simpa only [mul_zero,zero_mul,Rectangle.later_zero] using v

theorem row_odd (h : l.val = 2*T) (p : InSlab (2*L) a) (e : 2*L < l.val)
    (i : ℕ) (q : (i+2)*L ≤ T) : rowEntry ν β (oddPart L a) L 0 (i+1) ≤ 0 := by
  have r : InSlab (2*L) (a.comp (middle L g l)) := SlabReflection.reflects e p
  have v := row_mirror ν β h (in_scale (p.sub r) (1/2)) i q
  have neg : (oddPart L a).comp (middle L g l) = (-1:ℝ) • oddPart L a := by
    apply ContinuousMap.ext
    intro U
    simp only [ContinuousMap.comp_apply,odd_value,neg_one_smul,ContinuousMap.neg_apply]
  change 0 ≤ moment _ (later _ (oddPart L a)) ((oddPart L a).comp (middle L g l)) at v
  rw [neg,moment_id,scale_left] at v
  rw [row_symmetric,rowEntry,moment_id]
  simp only [mul_zero,zero_mul,Rectangle.later_zero]
  linarith only [v]

theorem chain_control (h : l.val = 2*T) (p : InSlab (2*L) a) (e : 2*L < l.val)
    (n : 0 < N) (r : N*L ≤ T) (b : k ≤ N) :
    chainMoment ν β a L k ≤ (k:ℝ)*(moment (wilsonLaw g l β ν) a a + chainMoment ν β a L N/N) := by
  rw [← chain_single ν β a L]
  refine WallPrefix.control n (chain_split ν β a L) (square_pos _ _ _) (square_pos _ _ _) ?_ ?_
  · rw [chain_as_row,chain_as_row]
    exact WallPrefix.convex _ (row_symmetric _ _ _ _) (row_shift _ _ _ _)
      (fun i v => row_even ν β h p e i ((Nat.mul_le_mul_right _ v).trans r)) b
  rw [chain_as_row,chain_single]
  have v := WallPrefix.concave _ (row_symmetric ν β (oddPart L a) L)
    (row_shift ν β _ _) (fun i j => row_odd ν β h p e i ((Nat.mul_le_mul_right _ j).trans r)) b
  simpa only [rowEntry,mul_zero,zero_mul,Rectangle.later_zero] using v

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.evenPiece
#print axioms WilsonPublicCheck.SideMirror.even_fixed
#print axioms WilsonPublicCheck.SideMirror.chain_odd_part
#print axioms WilsonPublicCheck.SideMirror.chain_even_part
#print axioms WilsonPublicCheck.SideMirror.chainMoment
#print axioms WilsonPublicCheck.SideMirror.chain_split
#print axioms WilsonPublicCheck.SideMirror.rowEntry
#print axioms WilsonPublicCheck.SideMirror.row_symmetric
#print axioms WilsonPublicCheck.SideMirror.row_shift
#print axioms WilsonPublicCheck.SideMirror.chain_as_row
#print axioms WilsonPublicCheck.SideMirror.chain_single
#print axioms WilsonPublicCheck.SideMirror.row_mirror
#print axioms WilsonPublicCheck.SideMirror.row_even
#print axioms WilsonPublicCheck.SideMirror.row_odd
#print axioms WilsonPublicCheck.SideMirror.chain_control
