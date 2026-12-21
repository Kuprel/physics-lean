import CheckSpreadScore

/-!
# The sign of correlations of disjoint odd detectors

In coordinates with the chosen spatial direction first, the detector
is supported in a slab and is odd under reflection in its center.
For separated translates the reflection in the intermediate plane
takes one detector to the negative of the other.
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
variable {g : GaugeGroup} {l : ℕ+} {T L N w R : ℕ}
variable (σ : Equiv.Perm Axis) (y : Site l)

def OddBlock (L : ℕ) (a : C(Configuration g l,ℂ)) : Prop :=
  InSlab (2*L) a ∧ ∀ U, a (timeMirrorLinks (advance g l (2*L) U)) = -a U

theorem slide_frame (s : ℕ) (U : Configuration g l) :
    advance g l s (frame σ g y U) =
      frame σ g (y + sites σ l (jump l s)) U := by
  funext e
  have k : sites σ l (e.1+jump l s) = sites σ l e.1 + sites σ l (jump l s) := rfl
  change U (sites σ l (e.1+jump l s)+y,σ e.2) =
    U (sites σ l e.1+(y+sites σ l (jump l s)),σ e.2)
  rw [k,add_right_comm,add_assoc]

theorem through_frame (s : ℕ) (U : Configuration g l) :
    frame σ g y (shifted g (sites σ l (jump l s)) U) = advance g l s (frame σ g y U) := by
  rw [slide_frame]
  funext e
  change U (sites σ l e.1+y+sites σ l (jump l s),σ e.2) =
    U (sites σ l e.1+(y+sites σ l (jump l s)),σ e.2)
  rw [add_assoc]

variable {a : C(Configuration g l,ℂ)}

theorem odd_pair (h : l.val = 2*T) (p : OddBlock L a) {j k : ℕ} (b : j < k)
    (r : (k+1)*L ≤ T) :
    Paired σ T ((later (2*k*L) a).comp (frame σ g y))
      ((-1:ℝ) • ((later (2*j*L) a).comp (frame σ g y))) := by
  let d := (k-j-1)*L
  let s := (j+k+1)*L
  have e : d+s = 2*k*L := by
    unfold d s
    rw [← Nat.add_mul,show k-j-1+(j+k+1) = 2*k by omega]
  have t : s = d+(2*L+2*j*L) := by
    unfold d s
    rw [← Nat.add_mul,← Nat.add_mul,show k-j-1+(2+2*j) = j+k+1 by omega]
  have x : 2*L+d ≤ T := by
    unfold d
    rw [← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right L (by omega : 2+(k-j-1) ≤ k+1)) r
  have m : T < l.val := by
    have hl : 0 < l.val := l.property
    rw [h] at hl ⊢
    omega
  refine ⟨y+sites σ l (jump l s),later d a,Rectangle.later_in m x p.1,?_,?_⟩
  · apply ContinuousMap.ext
    intro U
    simp only [later,ContinuousMap.comp_apply,← slide_frame,advance_add,e]
  apply ContinuousMap.ext
  intro U
  simp only [later,ContinuousMap.comp_apply,← slide_frame,neg_one_smul]
  change -a (advance g l (2*j*L) (frame σ g y U)) =
    a (advance g l d (timeMirrorLinks (advance g l s (frame σ g y U))))
  rw [t,← advance_add,advance_mirror,← advance_add,p.2]

theorem moved_copies (z : Offset l) (e : z.val = sites σ l (jump l R))
    (a : C(Configuration g l,ℂ)) (k : ℕ) :
    copiesAt z (a.comp (frame σ g y)) k =
      (later (k*R) a).comp (frame σ g y) := by
  induction k with
  | zero => rw [copiesAt,zero_mul,Rectangle.later_zero]
  | succ k ih =>
    rw [copiesAt,ih]
    apply ContinuousMap.ext
    intro U
    simp only [moved,later,ContinuousMap.comp_apply,e,through_frame,advance_add,Nat.succ_mul]

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

theorem odd_sign (h : l.val = 2*T) (p : OddBlock L a) {j k : ℕ} (b : j < k)
    (r : (k+1)*L ≤ T) (v : OnWalls T ((later (2*j*L) a).comp (frame σ g y))) :
    rp ν β ((later (2*j*L) a).comp (frame σ g y))
      ((later (2*k*L) a).comp (frame σ g y)) ≤ 0 := by
  have u := paired_nonneg σ ν β h (odd_pair σ y h p b r)
  have f : OnWalls T ((-1:ℝ) • ((later (2*j*L) a).comp (frame σ g y))) :=
    fun U V e => congrArg ((-1:ℝ) • ·) (v U V e)
  rw [wall_rp ν β h f,rp,scale_left] at u
  unfold rp
  linarith only [u]


theorem odd_spread (h : l.val = 2*T) (z : Offset l) (e : z.val = sites σ l (jump l R))
    (p : OddBlock (w*R) a) (u : OnWalls T (a.comp (frame σ g y)))
    (b : 0 < N) (q : 0 < w) (r : N*(w*R) ≤ T) {f : C(Configuration g l,ℂ)}
    (v : InSlab T f) (d : InSlab T (moved f z))
    (good : 4*rp ν β f f ≤ (N:ℝ)*score (wilsonLaw g l β ν) f (a.comp (frame σ g y))) :
    rp ν β f f ≤ (N:ℝ)^3 * (2*(w:ℝ))^2 * rp ν β (moved f z-f) (moved f z-f) := by
  have j (i : Fin N) :
      copiesAt z (a.comp (frame σ g y)) (i.val*(2*w)) =
        (later (2*i.val*(w*R)) a).comp (frame σ g y) := by
    rw [moved_copies σ y z e,show i.val*(2*w)*R = 2*i.val*(w*R) by ring]
  have k (i j' : Fin N) (b : i < j') :
      rp ν β (copiesAt z (a.comp (frame σ g y)) (i.val*(2*w)))
        (copiesAt z (a.comp (frame σ g y)) (j'.val*(2*w))) ≤ 0 := by
    rw [j,j]
    apply odd_sign σ y ν β h p (show i.val < j'.val from b)
      (le_trans (Nat.mul_le_mul_right _ j'.isLt) r)
    rw [← j]
    exact copies_wall z u _
  rw [show 2*(w:ℝ) = ((2*w:ℕ):ℝ) by push_cast; rfl]
  refine spread_bound ν β z h u v d b (by positivity) ?_ good
  intro i j' ne
  rcases ne.lt_or_gt with l'|r'
  · exact k i j' l'
  rw [rp,reflect_swap]
  exact k j' i r'

end SideMirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.odd_sign
#print axioms WilsonPublicCheck.SideMirror.odd_spread
