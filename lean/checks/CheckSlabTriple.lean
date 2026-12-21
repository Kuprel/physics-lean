import checks.CheckWallDrop
import checks.CheckSlabMoments
import math.WallTriplet

/-!
# Three translates of an odd detector

With the detector odd about the middle of the slab, a single
spatial reflection square controls three autocorrelations at
equally spaced shifts. The step need not match the slab width.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror

variable {g : GaugeGroup} {l : ℕ+} {T L R H : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  {a : C(Configuration g l,ℂ)}

theorem odd_moment (p : OddBlock L a) (j : ℕ) :
    moment (wilsonLaw g l β ν) (later (j+2*L) a) a = -rp ν β a (later j a) := by
  have e : a.comp (middle L g l) = (-1:ℝ) • a := by
    rw [neg_one_smul]
    exact ContinuousMap.ext p.2
  rw [← behind,e,rp,scale_left,neg_one_mul]
  rfl

theorem reflection_form (k : l.val = 2*T) (p : OddBlock L a) (v : 2*L+H ≤ T)
    (r : ℝ) :
    let m := fun j => moment (wilsonLaw g l β ν) (later j a) a
    WallGradient.form r (m (2*L)) (m (H+2*L)) (m (H+H+2*L)) ≤ 0 := by
  have u : T < l.val := by rw [k]; have := half_positive k; omega
  have q := reflection_positive ν β k _
    ((in_scale (extend (show 2*L ≤ T by omega) p.1) r).sub (Rectangle.later_in u v p.1))
  have t := odd_moment ν β p 0
  rw [zero_add,Rectangle.later_zero] at t
  dsimp only [WallGradient.form]
  rw [t,odd_moment ν β p H,odd_moment ν β p (H+H),← Rectangle.later_add H H,← forward ν β a (later H a) H]
  unfold rp
  simp only [sub_left,sub_right,scale_left,scale_right,reflect_swap ν l β (later H a) a] at q
  linarith only [q]

variable (σ : Equiv.Perm Axis) (y : Site l) (z : Offset l)

theorem framed_moment (e : z.val = sites σ l (jump l R)) (k : l.val = 2*T)
    (b : OnWalls T (a.comp (frame σ g y))) (j : ℕ) :
    let A := a.comp (frame σ g y)
    rp ν β A (copiesAt z A j) =
    moment (wilsonLaw g l β ν) (later (j*R) a) a := by
  have g₀ : MeasurePreserving (frame σ g y) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν y β)
  dsimp only
  rw [← wall_rp ν β k b,moved_copies σ y z e,moment_map _ g₀]

theorem odd_triple (e : z.val = sites σ l (jump l R)) (k : l.val = 2*T)
    (p : OddBlock (L*R) a) (v : (2*L+H)*R ≤ T) (b : OnWalls T (a.comp (frame σ g y))) (r : ℝ) :
    let A := a.comp (frame σ g y)
    let m := fun j => rp ν β A (copiesAt z A j)
    WallGradient.form r (m (2*L)) (m (2*L+H)) (m (2*L+(H+H))) ≤ 0 := by
  dsimp only
  simp only [framed_moment ν β σ y z e k b]
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,
    Nat.add_comm (2*(L*R)),Nat.add_comm (2*(L*R))]
  apply reflection_form ν β k p _ r
  rwa [Nat.add_mul,Nat.mul_assoc] at v

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.odd_moment
#print axioms WilsonPublicCheck.SlabReflection.reflection_form
#print axioms WilsonPublicCheck.SlabReflection.framed_moment
#print axioms WilsonPublicCheck.SlabReflection.odd_triple
