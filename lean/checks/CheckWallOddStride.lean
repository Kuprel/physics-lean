import checks.CheckWallStrideWilson
import checks.CheckWallFrontier

/-!
# The finite-row bound at the actual odd projection

The coefficients and the row length can depend on the box. Only
the spatial extent of the row is constrained.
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
variable {g : GaugeGroup} {l : ℕ+} {T N w R : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) (σ : Equiv.Perm Axis) (y : Site l)
  {f : C(Configuration g l,ℂ)}

theorem odd_stride (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (n : 0 < N) (p : 0 < w) (r : N*(w*R) ≤ T) (v : InSlab T f)
    (b : 0 < oddScore ν β (w*R) σ y T f) :
    WallBessel.Limit (rp ν β f f) ((2*(w:ℝ))^2*rp ν β (moved f z-f) (moved f z-f))
      (oddScore ν β (w*R) σ y T f - rp ν β f f/N) := by
  obtain ⟨a,c,u,s⟩ := (block_best ν β (w*R) σ y T f).1
  let A := a.comp (frame σ g y)
  have eq (i : Fin N) : copiesAt z A (i.val*(2*w)) =
      (later (2*i.val*(w*R)) a).comp (frame σ g y) := by
    unfold A
    rw [moved_copies σ y z e,show i.val*(2*w)*R = 2*i.val*(w*R) by ring]
  have sg (i k : Fin N) (hik : i < k) :
      rp ν β (copiesAt z A (i.val*(2*w))) (copiesAt z A (k.val*(2*w))) ≤ 0 := by
    rw [eq,eq]
    apply odd_sign σ y ν β h c (show i.val < k.val from hik)
      (le_trans (Nat.mul_le_mul_right _ k.isLt) r)
    rw [← eq]
    exact copies_wall z u _
  rw [← s] at b ⊢
  rw [show 2*(w:ℝ) = ((2*w:ℕ):ℝ) by push_cast; rfl]
  refine row_estimate ν β z h u v n (by positivity) ?_ b
  intro i k ne
  rcases ne.lt_or_gt with t|t
  · exact sg i k t
  rw [rp,reflect_swap]
  exact sg k i t

theorem gradient_stride (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (n : 0 < N) (p : 0 < w) (r : N*(w*R) ≤ T)
    (v : ∀ U V, EqOn U V (front l T) → f U = f V)
    (b : 0 < oddScore ν β (w*R) σ y T (gradient f z)) :
    WallBessel.Limit (2*(rp ν β f f-rp ν β f (moved f z)))
      ((2*(w:ℝ))^2*(2*(4*(rp ν β f f-rp ν β f (moved f z)) -
        (rp ν β f f-rp ν β f (moved f (twiceOffset z)))))) (oddScore ν β (w*R) σ y T (gradient f z) -
      2*(rp ν β f f-rp ν β f (moved f z))/N) := by
  have x : InSlab T f := fun _ _ c => v _ _ (c.mono subset_union_left)
  have j : InSlab T (gradient f z) := x.sub (half_move z x)
  have t := odd_stride ν β z σ y h e n p r j b
  have k : rp ν β (gradient f z) (gradient f z) =
      2*(rp ν β f f-rp ν β f (moved f z)) := change_sq ν β f z
  have d := gradient_change ν β f z
  dsimp only at d
  rwa [d,k] at t

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.odd_stride
#print axioms WilsonPublicCheck.SideMirror.gradient_stride
