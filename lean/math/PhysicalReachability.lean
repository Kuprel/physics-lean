import math.WeightedReachability

/-!
# Reachability with the laboratory's own reversible controls

Take all available changes having an available inverse. Their operator
image is precisely the space on which the path condition is imposed. Every
identification below is on preparations, without an assumption that
arbitrary affine automorphisms can be performed in the laboratory.
-/
namespace Theory.PhysicalReachability
noncomputable section
open Set ModelOperations AffineControlCharts

variable {V W I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (O : Operations V)

/-- Units of the available-change monoid are exactly the reversible devices. -/
def operators : O.changesˣ →* (V →L[ℝ] V) where
  toFun g := LinearMap.toContinuousLinearMap (g.val.val : V →ₗ[ℝ] V)
  map_one' := ContinuousLinearMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => rfl

theorem faithful : Function.Injective (operators O) := by
  intro g h e
  exact Units.val_injective (Subtype.ext (LinearMap.ext fun x =>
    DFunLike.congr_fun e x))

theorem available (g : O.changesˣ) : (operators O g).toLinearMap ∈ O.changes :=
  g.val.property

theorem exact_image (f : V →L[ℝ] V) :
    f ∈ range (operators O) ↔ f.toLinearMap ∈ O.changes ∧
      ∃ b ∈ O.changes, f.toLinearMap * b = 1 ∧ b * f.toLinearMap = 1 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨available O g,g.inv.val,g.inv.property,congrArg Subtype.val g.val_inv,
      congrArg Subtype.val g.inv_val⟩
  · rintro ⟨hf,b,hb,e,d⟩
    exact ⟨⟨⟨_,hf⟩,⟨_,hb⟩,Subtype.ext e,Subtype.ext d⟩,ContinuousLinearMap.ext fun _ => rfl⟩
end
end Theory.PhysicalReachability
