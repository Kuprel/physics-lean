import math.AffineBit
import math.ControlComposition

/-!
# A common origin for devices on a normalized slice

Only the affine geometry enters the fixed-point argument. In particular,
no assumption about the topology of the available devices is needed.
Surjectivity on spanning preparations gives the mathematical inverse.
-/

namespace Theory.ControlOrigins
open Set ModelOperations Symmetries
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (O : Operations V) (C : V ≃ₗ[ℝ] ℝ × W) {S : Set W}

/-- Express a device on the affine hyperplane of normalized states. -/
def onSlice (f : Module.End ℝ V) : W →ᵃ[ℝ] W where
  toFun x := (C (f (C.symm (1,x)))).2
  linear := LinearMap.snd ℝ ℝ W ∘ₗ C.toLinearMap ∘ₗ f ∘ₗ C.symm.toLinearMap ∘ₗ
    LinearMap.inr ℝ ℝ W
  map_vadd' p v := by
    change (C (f (C.symm (1,v + p)))).2 =
      (C (f (C.symm (0,v)))).2 + (C (f (C.symm (1,p)))).2
    rw [show ((1 : ℝ), v + p) = (0,v) + (1,p) by simp, map_add, map_add, map_add]
    rfl

variable (sp : Submodule.span ℝ O.states = ⊤)
  (image : C '' O.states = (fun x => ((1 : ℝ),x)) '' S)

include sp image in
/-- Preservation of the first coordinate extends from states to all vectors. -/
theorem height {f : Module.End ℝ V} (hf : f ∈ O.changes) (x : V) :
    (C (f x)).1 = (C x).1 := by
  let u := (LinearMap.fst ℝ ℝ W).comp C.toLinearMap
  have one (y) (hy : y ∈ O.states) : u y = 1 := by
    obtain ⟨_,_,e⟩ := image.subset (mem_image_of_mem C hy)
    exact (congrArg Prod.fst e).symm
  exact LinearMap.congr_fun (show u.comp f = u from LinearMap.ext_on sp fun y hy =>
    (one _ (moves O hf hy)).trans (one _ hy).symm) x

include sp image in
theorem onSlice_eval {f : Module.End ℝ V} (hf : f ∈ O.changes) (x : W) :
    C (f (C.symm (1,x))) = (1, onSlice C f x) := by
  refine Prod.ext ?_ rfl
  change (C (f (C.symm (1,x)))).1 = 1
  rw [height O C sp image hf,C.apply_symm_apply]

include sp image in
/-- The induced map is bijective on the entire affine plane. The inverse
need not yet be one of the available devices. -/
theorem onSlice_bijective [FiniteDimensional ℝ V] {f : Module.End ℝ V} (hf : f ∈ O.changes) :
    Function.Bijective (onSlice C f) := by
  obtain ⟨hinj,hsurj⟩ := bijective_on_span O sp hf
  constructor
  · intro x y e
    have eq : C (f (C.symm (1,x))) = C (f (C.symm (1,y))) := by
      rw [onSlice_eval O C sp image hf, onSlice_eval O C sp image hf, e]
    exact congrArg Prod.snd (C.symm.injective (hinj (C.injective eq)))
  · intro y
    obtain ⟨a,ha⟩ := hsurj (C.symm (1,y))
    have e : C (f a) = (1,y) := by rw [ha,C.apply_symm_apply]
    have h : C a = (1,(C a).2) := by
      refine Prod.ext ?_ rfl
      change (C a).1 = 1
      rw [← height O C sp image hf,e]
    refine ⟨(C a).2,?_⟩
    change (C (f (C.symm (1,(C a).2)))).2 = y
    rw [← h,C.symm_apply_apply,e]

include image in
theorem onSlice_onto {f : Module.End ℝ V} (hf : f ∈ O.changes) :
    onSlice C f '' S = S := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,ea⟩ := image.symm.subset ⟨x,hx,rfl⟩
    obtain ⟨y,hy,ey⟩ := image.subset (mem_image_of_mem C (moves O hf ha))
    change (C (f (C.symm (1,x)))).2 ∈ S
    change C a = (1,x) at ea
    rw [← ea,C.symm_apply_apply,← ey]
    exact hy
  · intro y hy
    obtain ⟨b,hb,eb⟩ := image.symm.subset ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (O.onto f hf).symm.subset hb
    obtain ⟨x,hx,ex⟩ := image.subset (mem_image_of_mem C ha)
    refine ⟨x,hx,?_⟩
    change (C (f (C.symm (1,x)))).2 = _
    change ((1 : ℝ),x) = C a at ex
    rw [ex,C.symm_apply_apply,eb]

include sp image in
/-- There is a normalized preparation fixed by all the devices. -/
theorem fixed_origin [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (shape : FiniteShape S) (mix : Convex ℝ S) :
    ∃ p ∈ S, ∀ f ∈ O.changes, f (C.symm (1,p)) = C.symm (1,p) := by
  obtain ⟨p,hp,fixed⟩ := AffineBit.fixed_state shape.1 shape.2 mix
  refine ⟨p,hp,?_⟩
  intro f hf
  let g : Symmetry S :=
    ⟨AffineEquiv.ofBijective (onSlice_bijective O C sp image hf), onSlice_onto O C image hf⟩
  have e : onSlice C f p = p := fixed g
  apply C.injective
  rw [onSlice_eval O C sp image hf,e,C.apply_symm_apply]

end
end Theory.ControlOrigins
