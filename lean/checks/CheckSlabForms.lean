import checks.CheckSlabMoments
import math.SlabStencil

/-!
# Even differences of a reflected correlation

The second difference at twice the base spacing is obtained by
subtracting a translate from the observable on both sides of
the reflection. The observable may be any continuous function
supported on the available slab.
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
variable {g : GaugeGroup} {l : ℕ+} {T s k i : ℕ} (ν : Measure g.image)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (W : ℕ) (a : C(Configuration g l,ℂ))

def radial (i : ℕ) := rp ν β a (later (2*i*W) a)

theorem radial_zero (i : ℕ) :
    radial ν β W a i = rp ν β (later (i*W) a) (later (i*W) a) := by
  rw [radial,forward,Rectangle.later_add,show 2*i*W=i*W+i*W by ring]

theorem radial_step :
    pairStep (radial ν β W a) = radial ν β W (a - later (2*W) a) := by
  funext i
  have e : later (2*i*W) (a - later (2*W) a) =
      later (2*i*W) a - later (2*i*W) (later (2*W) a) := rfl
  have v (f j : C(Configuration g l,ℂ)) :
      rp ν β (later (2*W) f) j = rp ν β f (later (2*W) j) := forward ν β f j _
  unfold pairStep radial
  rw [e,Rectangle.later_add]
  have p (f j b : C(Configuration g l,ℂ)) :
      rp ν β (f-j) b = rp ν β f b - rp ν β j b := sub_left _ _ _ _ _
  have q (f j b : C(Configuration g l,ℂ)) :
      rp ν β f (j-b) = rp ν β f j - rp ν β f b := sub_right _ _ _ _ _
  rw [p,q,q,v,v,Rectangle.later_add,Rectangle.later_add,
    show 2*W+2*i*W=2*(i+1)*W by ring,
    show 2*i*W+2*W=2*(i+1)*W by ring,
    show 2*(i+1)*W+2*W=2*(i+2)*W by ring]
  ring

theorem radial_positive (h : l.val = 2*T) (u : InSlab s a)
    (t : s+(2*k+i)*W ≤ T) : 0 ≤ diff (2*k) (radial ν β W a) i := by
  have w : T < l.val := by rw [h]; have := half_positive h; omega
  induction k generalizing s a with
  | zero =>
    rw [Nat.mul_zero,diff,radial_zero]
    exact reflection_positive ν β h _ (Rectangle.later_in w (by simpa using t) u)
  | succ k ih =>
    rw [Nat.mul_succ,take_two,radial_step]
    have b : s+2*W+(2*k+i)*W ≤ T := by
      rw [show s+2*W+(2*k+i)*W = s+(2*(k+1)+i)*W by ring]
      exact t
    exact ih _ (s:=s+2*W) ((extend (by omega) u).sub (Rectangle.later_in (by omega) le_rfl u)) b

def extent (n : ℕ) := 1+2*n+rangeNeeded n

theorem radial_bound (h : l.val = 2*T) (u : InSlab W a) (t : extent k * W ≤ T) :
    |diff (2*k) (radial ν β W a) 0| ≤ 2*cost ν β a := by
  refine SlabDifference.bounded (cost_nonneg ν β a) (fun _ => ceiling ν β a _) ?_
  intro j b m y
  apply radial_positive _ _ _ _ h u
  rw [show W+(2*j+m)*W=(1+2*j+m)*W by ring]
  exact (Nat.mul_le_mul_right _ (by unfold extent; omega)).trans t

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.radial
#print axioms WilsonPublicCheck.SlabReflection.radial_zero
#print axioms WilsonPublicCheck.SlabReflection.radial_step
#print axioms WilsonPublicCheck.SlabReflection.radial_positive
#print axioms WilsonPublicCheck.SlabReflection.extent
#print axioms WilsonPublicCheck.SlabReflection.radial_bound
