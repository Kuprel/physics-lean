import checks.CheckSlabCovariance
import checks.CheckWallErrors
import math.SlabTolerance

/-!
# A necessary condition for a good predictor in a slab

After summing consecutive translates, test ordinary spatial
autocorrelations at widely separated odd multiples of the slab width.
No parity condition is imposed on the predictor.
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
open SideMirror SlabDifference

variable {g : GaugeGroup} {l : ℕ+} {T n L R : ℕ}
  {a f : C(Configuration g l,ℂ)} (σ : Equiv.Perm Axis) (y : Site l)
  (z : Offset l)

def frontSum (L R : ℕ) (a : C(Configuration g l,ℂ)) :=
  ∑ j : Fin (L+1), later (j.val*R) a

theorem front_in (q : 2*(L*R) < l.val) (u : InSlab (L*R) a) :
    InSlab (2*(L*R)) (frontSum L R a) := by
  have w (j : Fin (L+1)) : InSlab (2*(L*R)) (later (j.val*R) a) := by
    apply Rectangle.later_in q _ u
    rw [← Nat.add_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  intro U V e
  simp only [frontSum,ContinuousMap.sum_apply,fun j => w j U V e]

theorem front_frame (e : z.val = sites σ l (jump l R)) (L : ℕ) (a : C(Configuration g l,ℂ)) :
    (frontSum L R a).comp (frame σ g y) = collect z (L+1) (a.comp (frame σ g y)) := by
  ext U
  simp only [collect,frontSum,ContinuousMap.comp_apply,ContinuousMap.sum_apply,moved_copies σ y z e]

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def correlation (L : ℕ) (f : C(Configuration g l,ℂ)) (i : ℕ) :=
  rp ν β (collect z (L+1) f) (copiesAt z (collect z (L+1) f) ((2*i+1)*(2*L)))

theorem prediction (e : z.val = sites σ l (jump l R)) (h : l.val = 2*T)
    (v : InSlab T f) (u : InSlab (L*R) a) (b : OnWalls T (a.comp (frame σ g y)))
    (r : extent n * (2*(L*R)) ≤ T)
    (t : (1-tolerance n ^ 2)*rp ν β f f ≤ score (wilsonLaw g l β ν) f (a.comp (frame σ g y))) :
    |diff (2*n) (correlation z ν β L f) 0| ≤ 25*(((L+1:ℕ):ℝ)^2*rp ν β f f) := by
  have q : 2*(L*R) < l.val := by
    have m : 1 ≤ extent n := by unfold extent; omega
    have f₀ : 2*(L*R) ≤ T := (Nat.le_mul_of_pos_left _ m).trans r
    rw [h]
    have := half_positive h
    omega
  have c := collected_error ν β z h v b (tolerance_pos n) (tolerance_lt n).le t (L+1)
  have k : OnWalls T ((frontSum L R a).comp (frame σ g y)) := by
    rw [front_frame σ y z e]
    exact collected_wall z b _
  apply tolerate (f:=ordinary ν β (L*R) (frontSum L R a))
    (mul_nonneg (sq_nonneg _) (reflection_positive ν β h _ v))
  · intro i
    rw [frame_to_space ν β _ σ y z e k h i,front_frame σ y z e]
    exact c.2 _
  refine (ordinary_bound ν β _ _ h (front_in q u) r).trans ?_
  rw [← framed_cost ν β _ σ y,cost,wall_rp ν β h k,front_frame σ y z e]
  refine (mul_le_mul_of_nonneg_left c.1 (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  rw [← mul_assoc,show (6:ℝ)*4=24 by norm_num]
  rfl

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.frontSum
#print axioms WilsonPublicCheck.SlabReflection.front_in
#print axioms WilsonPublicCheck.SlabReflection.front_frame
#print axioms WilsonPublicCheck.SlabReflection.correlation
#print axioms WilsonPublicCheck.SlabReflection.prediction
