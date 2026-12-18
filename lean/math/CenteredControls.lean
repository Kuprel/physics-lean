import math.ControlOrigins
import math.ClosedChanges

/-!
# Linearizing devices at a fixed point

Restriction to the weight-zero space gives a representation of the
available units. When every available map has an available inverse this
representation realizes the whole monoid. Its image is closed if the
original devices form a closed set in any finite system of coordinates.
-/

namespace Theory.ControlOrigins
open Set ModelOperations CompactDevices
noncomputable section

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (O : Operations V) (C : V ≃ₗ[ℝ] ℝ × W)

/-- Restriction to differences of states. -/
def direction (f : Module.End ℝ V) : W →L[ℝ] W :=
  (onSlice C f).linear.toContinuousLinearMap

/-- Extend the linear action on differences without changing total weight. -/
def extend (T : W →L[ℝ] W) : Module.End ℝ V :=
  C.symm.toLinearMap ∘ₗ LinearMap.id.prodMap T.toLinearMap ∘ₗ C.toLinearMap

omit [FiniteDimensional ℝ W] in
theorem extend_eval (T : W →L[ℝ] W) (x : V) :
    C (extend C T x) = ((C x).1,T (C x).2) :=
  C.apply_symm_apply _

omit [FiniteDimensional ℝ W] in
theorem extend_injective : Function.Injective (extend C) := by
  intro T R e
  ext x
  have h := extend_eval C T (C.symm (0,x))
  rw [e,extend_eval,C.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

theorem extend_continuous (B : V ≃ₗ[ℝ] U) :
    Continuous (fun T => chartAction B (extend C T)) := by
  apply continuous_clm_apply.mpr
  intro x
  let D := C.symm.trans B
  let y := C (B.symm x)
  change Continuous (fun T : W →L[ℝ] W => D (y.1,T y.2))
  exact D.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_const.prodMk (continuous_id.clm_apply continuous_const))

variable (weight : ∀ f ∈ O.changes, ∀ x, (C (f x)).1 = (C x).1)
  (fixed : ∀ f ∈ O.changes, f (C.symm (1,0)) = C.symm (1,0))

include weight in
theorem direction_eval {f : Module.End ℝ V} (hf : f ∈ O.changes) (x : W) :
    C (f (C.symm (0,x))) = (0,direction C f x) := by
  refine Prod.ext ?_ rfl
  change (C (f (C.symm (0,x)))).1 = 0
  rw [weight f hf,C.apply_symm_apply]

include weight fixed in
theorem extend_direction {f : Module.End ℝ V} (hf : f ∈ O.changes) :
    extend C (direction C f) = f := by
  apply LinearMap.ext
  intro x
  apply C.injective
  have split : x = (C x).1 • C.symm (1,0) + C.symm (0,(C x).2) := by
    apply C.injective
    rw [map_add,map_smul,C.apply_symm_apply,C.apply_symm_apply]
    simp
  rw [extend_eval]
  conv_rhs => rw [split]
  rw [map_add,map_smul,fixed f hf,map_add,map_smul,C.apply_symm_apply,
    direction_eval O C weight hf]
  simp

/-- Only weight preservation is needed to get an action on differences. -/
def representation (weight : ∀ f ∈ O.changes, ∀ x, (C (f x)).1 = (C x).1) :
    O.changesˣ →* (W →L[ℝ] W) where
  toFun g := direction C g.val.val
  map_one' := by
    ext x
    change (C (C.symm (0,x))).2 = x
    rw [C.apply_symm_apply]
  map_mul' g h := by
    ext x
    change (C (g.val.val (h.val.val (C.symm (0,x))))).2 =
      (C (g.val.val (C.symm (0,direction C h.val.val x)))).2
    rw [← direction_eval O C weight h.val.property,C.symm_apply_apply]

include weight fixed in
theorem realized (rev : Reversible O) (f : Module.End ℝ V) :
    f ∈ O.changes ↔ ∃ g, extend C (representation O C weight g) = f := by
  constructor
  · intro hf
    obtain ⟨h,hh,fh,hf'⟩ := rev f hf
    let g : O.changesˣ := ⟨⟨f,hf⟩,⟨h,hh⟩,Subtype.ext fh,Subtype.ext hf'⟩
    exact ⟨g,extend_direction O C weight fixed hf⟩
  · rintro ⟨g,rfl⟩
    rw [show extend C (representation O C weight g) = g.val.val from
      extend_direction O C weight fixed g.val.property]
    exact g.val.property

include weight fixed in
theorem closed_representation (rev : Reversible O) (B : V ≃ₗ[ℝ] U)
    (h : IsClosed (chartAction B '' (O.changes : Set (Module.End ℝ V)))) :
    IsClosed (range (representation O C weight)) := by
  have eq : range (representation O C weight) =
      (fun T => chartAction B (extend C T)) ⁻¹'
        (chartAction B '' (O.changes : Set (Module.End ℝ V))) := by
    ext T
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,(realized O C weight fixed rev _).mpr ⟨g,rfl⟩,rfl⟩
    · rintro ⟨f,hf,e⟩
      obtain ⟨g,hg⟩ := (realized O C weight fixed rev f).mp hf
      exact ⟨g,extend_injective C (hg.trans (chart_faithful B e))⟩
  rw [eq]
  exact h.preimage (extend_continuous C B)

end
end Theory.ControlOrigins
