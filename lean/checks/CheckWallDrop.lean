import checks.CheckAdjacentWalls
import checks.CheckSlabCenter
import math.WallScale

/-!
# From an odd score to a difference between neighbors

The detector is first centered inside the prescribed wider slab.
An array of translates has pairwise nonpositive correlations by
Wilson reflection positivity. The numbers tested against the
target therefore have to change between some adjacent pair.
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

variable {g : GaugeGroup} {l : ℕ+} {T L K N R w : ℕ} (σ : Equiv.Perm Axis) (y : Site l)
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  {a f : C(Configuration g l,ℂ)}

theorem center_odd (h : 2*K < l.val) (d : L ≤ K)
    (u : OddBlock L a) :
    ∃ x : Site l, ∃ b, OddBlock K b ∧ b.comp (frame σ g x) = a.comp (frame σ g y) := by
  let s := sites σ l (jump l (K-L))
  refine ⟨y-s,later (K-L) a,
    ⟨SlabReflection.room h d u.1,SlabReflection.centered d u.2⟩,?_⟩
  apply ContinuousMap.ext
  intro U
  simp only [later,ContinuousMap.comp_apply,slide_frame,show y-s+s = y by abel,s]

theorem score_increases (h : 2*K < l.val) (d : L ≤ K) (f : C(Configuration g l,ℂ)) :
    ∃ x, oddScore ν β L σ y T f ≤ oddScore ν β K σ x T f := by
  obtain ⟨a,p,q,z⟩ := (block_best ν β L σ y T f).1
  obtain ⟨x,b,k,e⟩ := center_odd σ y h d p
  exact ⟨x,(block_best ν β K σ x T f).2 ⟨b,k,e.symm ▸ q,by rw [e,z]⟩⟩

theorem frame_pair (f a : C(Configuration g l,ℂ)) :
    moment (wilsonLaw g l β ν) (f.comp (restore σ y g)) a =
      moment (wilsonLaw g l β ν) f (a.comp (frame σ g y)) := by
  have k : MeasurePreserving (frame σ g y) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν y β)
  have b := moment_map _ k (f.comp (restore σ y g)) a
  rw [show (f.comp (restore σ y g)).comp (frame σ g y) = f from
    ContinuousMap.ext fun U => congrArg f (restore_frame σ y U)] at b
  exact b.symm

theorem normalized_cost (h : l.val = 2*T) (u : OnWalls T (a.comp (frame σ g y))) :
    moment (wilsonLaw g l β ν) a a = rp ν β (a.comp (frame σ g y)) (a.comp (frame σ g y)) := by
  have k : MeasurePreserving (frame σ g y) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν y β)
  exact (moment_map _ k a a).symm.trans (wall_rp ν β h u _)

theorem neighbor_contrast (h : l.val = 2*T) (z : Offset l)
    (e : z.val = sites σ l (jump l R))
    (u : OnWalls T (a.comp (frame σ g y))) (m : ℕ) (r : ℝ) :
    let D := a.comp (frame σ g y)
    let x := y + sites σ l (jump l (m*(2*w)*R))
    changeScore σ x ν β (w*R) f (r • a) =
      2*r * (rp ν β (copiesAt z D (m*(2*w))) f -
        rp ν β (copiesAt z D ((m+1)*(2*w))) f) - r^2*rp ν β D D := by
  intro D x
  have left : copiesAt z D (m*(2*w)) = a.comp (frame σ g x) := by
    rw [moved_copies σ y z e]
    exact ContinuousMap.ext fun U => congrArg a (slide_frame σ y _ U)
  have right : copiesAt z D ((m+1)*(2*w)) = (later (2*(w*R)) a).comp (frame σ g x) := by
    rw [moved_copies σ y z e]
    apply ContinuousMap.ext
    intro U
    unfold x
    simp only [later,ContinuousMap.comp_apply,← slide_frame,advance_add]
    rw [show (m+1)*(2*w)*R = 2*(w*R) + m*(2*w)*R by ring]
  unfold changeScore
  rw [WallContrast.scaled,frame_pair,frame_pair,normalized_cost σ y ν β h u,
    ← left,show (a.comp (advance g l (2*(w*R)))).comp (frame σ g x) =
      copiesAt z D ((m+1)*(2*w)) from right.symm,
    wall_rp ν β h (copies_wall z u _),wall_rp ν β h (copies_wall z u _)]

theorem neighbor_witness (h : l.val = 2*T) (z : Offset l)
    (e : z.val = sites σ l (jump l R)) (p : OddBlock (w*R) a)
    (u : OnWalls T (a.comp (frame σ g y))) (v : InSlab T f)
    (room : N*(w*R) ≤ T) (n : 0 < N) {ε : ℝ} (q : 4 ≤ (N:ℝ)*ε)
    (b : 0 < rp ν β f f)
    (s : ε*rp ν β f f ≤ score (wilsonLaw g l β ν) f (a.comp (frame σ g y))) :
    ∃ x a', Reads (patch σ x (w*R) T) a' ∧
      ε/(4*(N:ℝ)^2)*rp ν β f f ≤ changeScore σ x ν β (w*R) f a' := by
  let D := a.comp (frame σ g y)
  let B (k : ℕ) := copiesAt z D (k*(2*w))
  have sg (i j : Fin N) (k : i < j) : rp ν β (B i) (B j) ≤ 0 := by
    have eq (m : ℕ) : B m = (later (2*m*(w*R)) a).comp (frame σ g y) := by
      unfold B D
      rw [moved_copies σ y z e,show m*(2*w)*R = 2*m*(w*R) by ring]
    rw [eq,eq]
    apply odd_sign σ y ν β h p (show i.val < j.val from k)
      ((Nat.mul_le_mul_right _ j.isLt).trans room)
    rw [← eq]
    exact copies_wall z u _
  have pair (i j : Fin N) (d : i ≠ j) : rp ν β (B i) (B j) ≤ 0 := by
    rcases d.lt_or_gt with t|t
    · exact sg i j t
    rw [rp,reflect_swap]
    exact sg j i t
  have direct := sum_overlap ν β h v (fun i : Fin N => B i) (fun i => copies_wall z u _) pair
  have diag (i : Fin N) : rp ν β (B i) (B i) = rp ν β D D := copies_square ν β z D _
  simp only [diag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at direct
  rw [score,wall_rp ν β h u,wall_rp ν β h u] at s
  have s' : ε * rp ν β f f ≤ 2*rp ν β (B 0) f - rp ν β D D := by
    simpa only [B,zero_mul,copiesAt,D] using s
  obtain ⟨j,_,witness⟩ := WallScale.neighbor (fun k => rp ν β (B k) f) b
    (reflection_positive ν β h D (in_half u)) n q s' direct
  let x := y + sites σ l (jump l (j*(2*w)*R))
  let r := 1/(2*(N:ℝ))
  refine ⟨x,r • a,?_,(witness.trans_eq (neighbor_contrast σ y ν β (f := f)
    (w := w) h z e u j r).symm)⟩
  have iden : B j = a.comp (frame σ g x) := by
    unfold B D
    rw [moved_copies σ y z e]
    exact ContinuousMap.ext fun U => congrArg a (slide_frame σ y _ U)
  have wall : OnWalls T (a.comp (frame σ g x)) := iden ▸ (show OnWalls T (B j) from copies_wall z u _)
  refine (patch_mem σ x).mpr ⟨in_scale p.1 r,?_⟩
  exact fun U V k => congrArg (r • ·) (wall U V k)

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.center_odd
#print axioms WilsonPublicCheck.SideMirror.score_increases
#print axioms WilsonPublicCheck.SideMirror.frame_pair
#print axioms WilsonPublicCheck.SideMirror.normalized_cost
#print axioms WilsonPublicCheck.SideMirror.neighbor_contrast
#print axioms WilsonPublicCheck.SideMirror.neighbor_witness
