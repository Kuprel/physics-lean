import FromAxioms.AnyLevels

/-!
# Identifying preparations, reversible changes and effects together

A linear map on weighted preparations restricts to an affine map on
normalized ones. Equality of operations is always evaluated there.
-/
namespace FromAxioms.ModelOperations
open Matrix StateAutomorphisms KadisonWigner UnitaryActions StateEffects ManyBits
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

structure Operations (V : Type*) [AddCommGroup V] [Module ℝ V] where
  states : Set V
  changes : Submonoid (Module.End ℝ V)
  effects : Set (Module.Dual ℝ V)
  onto : ∀ f ∈ changes, ⇑f '' states = states
  valid : ∀ g ∈ effects, Set.MapsTo g states (Set.Icc (0 : ℝ) 1)

variable (O : Operations V) (C : V →ₗ[ℝ] Matrix ι ι ℂ)

def changes : Set (M → M) :=
  {f | ∃ g ∈ O.changes, ∀ x ∈ O.states, f (C x) = C (g x)}

def effects : Set (M → ℝ) :=
  {f | ∃ g ∈ O.effects, ∀ x ∈ O.states, f (C x) = g x}

theorem moves {g : Module.End ℝ V} (hg : g ∈ O.changes) :
    Set.MapsTo g O.states O.states := by
  intro x hx
  exact (O.onto _ hg).subset ⟨x,hx,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem lift_change (h : Function.Injective C) {g : Module.End ℝ V} (hg : g ∈ O.changes) :
    ∃ f ∈ changes O C, ∀ x, f (C x) = C (g x) := by
  let f := C ∘ₗ g ∘ₗ C.leftInverse
  have he (x) : f (C x) = C (g x) := by
    change C (g (C.leftInverse (C x))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h)]
  exact ⟨f,⟨g,hg,fun x _ => he x⟩,he⟩

omit [Fintype ι] [DecidableEq ι] in
theorem laws (h : Function.Injective C) : Laws (⇑C '' O.states) (changes O C) where
  one := ⟨1,O.changes.one_mem,fun _ _ => rfl⟩
  comp := by
    rintro f ⟨a,ha,he⟩ g ⟨b,hb,hf⟩
    refine ⟨a * b,O.changes.mul_mem ha hb,fun x hx => ?_⟩
    rw [Function.comp_apply,hf x hx,he _ (moves O hb hx)]
    rfl
  onto := by
    rintro f ⟨a,ha,he⟩
    have eq : Set.EqOn (f ∘ C) (C ∘ a) O.states := fun x hx => he x hx
    rw [← Set.image_comp,eq.image_eq,Set.image_comp,O.onto a ha]
  affine := by
    rintro f ⟨a,_,he⟩
    refine ⟨(C ∘ₗ a ∘ₗ C.leftInverse).toAffineMap,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change f (C x) = C (a (C.leftInverse (C x)))
    rw [he x hx,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h)]

/-- Operational post-processing of a complete measurement. -/
def Processing : Prop :=
  ∀ g ∈ O.changes, ∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    ∃ e ∈ O.effects, ∀ x ∈ O.states, e x = ∑ i, p i * (C (g x) i i).re

theorem exact_effects (h : Function.Injective C) (hs : ⇑C '' O.states = densities ι)
    (hall : AllGates (densities ι) (changes O C)) (hp : Processing O C) :
    ExactEffects (effects O C) := by
  apply manyBits_effects (G := changes O C) hall
  · rintro f ⟨g,hg,he⟩
    refine ⟨(g ∘ₗ C.leftInverse).toAffineMap,?_⟩
    rw [← hs]
    rintro _ ⟨x,hx,rfl⟩
    change f (C x) = g (C.leftInverse (C x))
    rw [he _ hx,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h)]
  · rintro f ⟨g,hg,he⟩
    rw [← hs]
    rintro _ ⟨x,hx,rfl⟩
    rw [he _ hx]
    exact O.valid g hg hx
  · rintro f ⟨g,hg,he⟩ p hp'
    obtain ⟨a,ha,ha'⟩ := hp g hg p hp'
    refine ⟨process p ∘ f,⟨a,ha,fun x hx => ?_⟩,fun _ _ => rfl⟩
    rw [Function.comp_apply,he x hx,ha' x hx,process]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p i * (basisP i * C (g x)).trace.re = _
    rw [basisP_eq,trace_single_mul,one_smul]

/-- A common affine identification and the two directions of both
operational statements, without quantifying over unphysical inputs. -/
structure Identifies : Prop where
  states : Set.BijOn C O.states (densities ι)
  change : ∀ g ∈ O.changes, ∃ U : M, Uᴴ * U = 1 ∧ ∀ x ∈ O.states, C (g x) = conjN U (C x)
  gate : ∀ U : M, Uᴴ * U = 1 → ∃ g ∈ O.changes, ∀ x ∈ O.states, C (g x) = conjN U (C x)
  effect : ∀ g ∈ O.effects, ∃ E : M, Effect E ∧ ∀ x ∈ O.states, g x = odds E (C x)
  test : ∀ E : M, Effect E → ∃ g ∈ O.effects, ∀ x ∈ O.states, g x = odds E (C x)

theorem identifies (hi : Function.Injective C) (hs : ⇑C '' O.states = densities ι)
    (hg : ExactGroup (changes O C)) (he : ExactEffects (effects O C)) :
    Identifies O C := by
  have hm : Set.MapsTo C O.states (densities ι) := fun x hx => hs.subset ⟨x,hx,rfl⟩
  refine ⟨⟨hm,hi.injOn,hs.symm.subset⟩,?_,?_,?_,?_⟩
  · intro g hg'
    obtain ⟨f,hf,hf'⟩ := lift_change O C hi hg'
    obtain ⟨U,hu,hu'⟩ := hg.2 f hf
    exact ⟨U,hu,fun x hx => (hf' x).symm.trans (hu' (hm hx))⟩
  · intro U hu
    obtain ⟨f,⟨g,hg',hf⟩,h⟩ := hg.1 U hu
    exact ⟨g,hg',fun x hx => (hf x hx).symm.trans (h (hm hx))⟩
  · intro g hg'
    have eq (x : V) : g (C.leftInverse (C x)) = g x := by
      rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
    obtain ⟨E,hE,h⟩ := he.1 (g ∘ C.leftInverse) ⟨g,hg',fun x _ => eq x⟩
    exact ⟨E,hE,fun x hx => (eq x).symm.trans (h (hm hx))⟩
  · intro E hE
    obtain ⟨f,⟨g,hg',hf⟩,h⟩ := he.2 E hE
    exact ⟨g,hg',fun x hx => (hf x hx).symm.trans (h (hm hx))⟩

end
end FromAxioms.ModelOperations
