import math.CenteredControls
import math.ProbabilityChart
import math.LiftedInverses

/-!
# Centering a weighted probability chart

Subtracting a point on the unit slice must subtract its multiple by
the weight on the full space. This shear leaves the observed weights
unchanged, including at zero. A translation of the decoder cancels it.
-/

namespace Theory.ControlOrigins
open Set StateCount Symmetries PairTables WeightedReachability ModelOperations
noncomputable section

variable {A : StateCount.System} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {S : Set W} (C : WeightedChart A S) (p : W)

def shift : ℝ × W →ₗ[ℝ] ℝ × W :=
  (LinearMap.fst ℝ ℝ W).prod
    (LinearMap.snd ℝ ℝ W - (LinearMap.fst ℝ ℝ W).smulRight p)

theorem shift_eval (t : ℝ) (v : W) : shift p (t,v) = (t,v - t • p) := rfl

theorem shift_one (v : W) : shift p (1,v) = (1,v - p) := by
  rw [shift_eval,one_smul]

theorem shift_injective : Function.Injective (shift p) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  simp only [shift_eval,Prod.mk.injEq] at h
  obtain ⟨rfl,e⟩ := h
  rw [sub_left_inj.mp e]

def shifted : WeightedChart A ((fun x => x - p) '' S) where
  coords := (shift p).comp C.coords
  faithful := fun _ hx _ hy h => C.faithful hx hy (shift_injective p h)
  image := by
    change (shift p ∘ C.coords) '' A.cone = _
    rw [Set.image_comp,C.image]
    ext z
    constructor
    · rintro ⟨_,⟨t,ht,v,hv,rfl⟩,rfl⟩
      exact ⟨t,ht,_,mem_image_of_mem _ hv,by rw [map_smul,shift_one]⟩
    · rintro ⟨t,ht,_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,⟨t,ht,v,hv,rfl⟩,by rw [map_smul,shift_one]⟩

theorem shift_shape (shape : FiniteShape S) : FiniteShape ((fun x => x - p) '' S) := by
  let H := Homeomorph.subRight p
  change FiniteShape (H '' S)
  exact ⟨shape.1.image H.continuous,by rw [← H.image_interior]; exact shape.2.image _⟩

theorem shifted_decode (x : A.Space) (hx : (C.coords x).1 = 1) :
    (AffineEquiv.constVAdd ℝ W p) ((shifted C p).coords x).2 = (C.coords x).2 := by
  change p + ((C.coords x).2 - (C.coords x).1 • p) = _
  rw [hx,one_smul,add_comm,sub_add_cancel]

variable (O : Operations A.Space) (shape : FiniteShape S)
  (sp : Submodule.span ℝ O.states = ⊤)
  (image : C.coords '' O.states = (fun x => ((1 : ℝ),x)) '' S)

include shape sp image in
/-- Choose an origin on the slice. This only uses preservation of the
preparations. The point works for every device simultaneously. -/
theorem choose_origin [FiniteDimensional ℝ W] :
    ∃ p ∈ S, ∀ f ∈ O.changes,
      f ((bitEquiv (shifted C p) (shift_shape p shape).2).symm (1,0)) =
        (bitEquiv (shifted C p) (shift_shape p shape).2).symm (1,0) := by
  let B := bitEquiv C shape.2
  have mix : Convex ℝ S := by
    have h := (Apart.base_convex (weight C)).linear_image (read C)
    rwa [WeightedReachability.normalized] at h
  obtain ⟨q,hq,fixed⟩ := fixed_origin O B sp image shape mix
  let D := bitEquiv (shifted C q) (shift_shape q shape).2
  have e : D.symm (1,0) = B.symm (1,q) := by
    apply D.injective
    rw [D.apply_symm_apply]
    change ((1 : ℝ),(0 : W)) = shift q (B (B.symm (1,q)))
    rw [B.apply_symm_apply,shift_one,sub_self]
  refine ⟨q,hq,?_⟩
  intro f hf
  change f (D.symm (1,0)) = D.symm (1,0)
  rw [e,fixed f hf]

include sp image in
/-- Closedness in any finite coordinates gives an exact centered
presentation by the group of units of the actual device monoid. -/
theorem closed_action [FiniteDimensional ℝ W]
    (hi : (interior S).Nonempty)
    (fixed : ∀ f ∈ O.changes,
      f ((bitEquiv C hi).symm (1,0)) = (bitEquiv C hi).symm (1,0))
    (tests : Submodule.span ℝ O.effects = ⊤)
    (h : IsClosed (CompactDevices.chartAction (Apart.coords A.Space) ''
      (O.changes : Set (Module.End ℝ A.Space)))) :
    ∃ ρ : O.changesˣ →* (W →L[ℝ] W), IsClosed (range ρ) ∧
      ∀ f, f ∈ O.changes ↔ ∃ g, liftChange C hi ρ g = f := by
  let B := bitEquiv C hi
  have total := fun f hf x => height O B sp image (f := f) hf x
  have rev := CompactDevices.inverse_of_closed_tests O (Apart.coords A.Space) sp tests h
  exact ⟨representation O B total,
    closed_representation O B total fixed rev (Apart.coords A.Space) h,
    realized O B total fixed rev⟩

end
end Theory.ControlOrigins
