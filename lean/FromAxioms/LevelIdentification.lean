import FromAxioms.ModelOperations

/-!
# One selected face for the states, changes and effects

The operational identification specifies a single linear embedding of
the weighted system. Its matrix chart is constructed by taking the block
of that embedding in the register chart.
-/
namespace FromAxioms.SelectedLevels
open Matrix StateAutomorphisms KadisonWigner UnitaryActions StateEffects
open ModelOperations LevelFace AnyLevels
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- the subspace conditions for a designated set of outcomes. Membership is tested by the
probability of all omitted outcomes together. -/
structure LevelIdentification (O : Operations V) (R : Operations W)
    (C : W →ₗ[ℝ] Matrix β β ℂ) (e : α ↪ β) (j : V →ₗ[ℝ] W) : Prop where
  faithful : Set.InjOn j O.states
  face : ⇑j '' O.states = {y ∈ R.states | (C y * outside e).trace = 0}
  extend : ∀ g ∈ O.changes, ∃ f ∈ R.changes, ∀ x ∈ O.states, f (j x) = j (g x)
  restrict : ∀ f ∈ R.changes, ⇑f '' (⇑j '' O.states) = ⇑j '' O.states →
    ∃ g ∈ O.changes, ∀ x ∈ O.states, f (j x) = j (g x)
  extendTest : ∀ g ∈ O.effects, ∃ f ∈ R.effects, ∀ x ∈ O.states, f (j x) = g x
  restrictTest : ∀ f ∈ R.effects, ∃ g ∈ O.effects, ∀ x ∈ O.states, f (j x) = g x

variable {O : Operations V} {R : Operations W} {C : W →ₗ[ℝ] Matrix β β ℂ}
  {e : α ↪ β} {j : V →ₗ[ℝ] W}

theorem identify (hr : Identifies R C) (h : LevelIdentification O R C e j) :
    Identifies O (block e ∘ₗ C ∘ₗ j) := by
  let L := block e ∘ₗ C ∘ₗ j
  have hj {x} (hx : x ∈ O.states) : j x ∈ R.states := (h.face.subset ⟨x,hx,rfl⟩).1
  have eq (x) (hx : x ∈ O.states) : L x ∈ densities α ∧ padN e (L x) = C (j x) := by
    have hm : C (j x) ∈ levelsFace e := ⟨hr.states.mapsTo (hj hx),(h.face.subset ⟨x,hx,rfl⟩).2⟩
    rw [levelsFace_eq] at hm
    obtain ⟨X,hX,he⟩ := hm
    change block e (C (j x)) ∈ _ ∧ padN e (block e (C (j x))) = _
    rw [← he,block_pad]
    exact ⟨hX,rfl⟩
  have ho : Set.BijOn L O.states (densities α) := by
    refine ⟨fun x hx => (eq x hx).1,fun x hx y hy he => ?_,?_⟩
    · exact h.faithful hx hy (hr.states.injOn (hj hx) (hj hy)
        (by rw [← (eq x hx).2,← (eq y hy).2,he]))
    intro X hX
    obtain ⟨y,hy,hy'⟩ := hr.states.surjOn (pad_mem e hX)
    have hm : y ∈ ⇑j '' O.states := h.face.symm.subset ⟨hy,by rw [hy',pad_outside,trace_zero]⟩
    obtain ⟨x,hx,rfl⟩ := hm
    exact ⟨x,hx,pad_injective e ((eq x hx).2.trans hy')⟩
  change Identifies O L
  refine ⟨ho,?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,hf'⟩ := h.extend g hg
    obtain ⟨U,_,hu⟩ := hr.change f hf
    have he (x) (hx : x ∈ O.states) : L (g x) = conjN (block e U) (L x) := by
      rw [← block_conj,(eq x hx).2,← hu _ (hj hx),hf' _ hx]
      rfl
    refine ⟨block e U,unitary_of_preserves ?_,he⟩
    intro X hX
    obtain ⟨x,hx,rfl⟩ := ho.surjOn hX
    rw [← he _ hx]
    exact ho.mapsTo (moves O hg hx)
  · intro U hu
    obtain ⟨f,hf,he⟩ := hr.gate _ (extend_unitary e hu)
    have hav (x) (hx : x ∈ O.states) : C (f (j x)) = padN e (conjN U (L x)) := by
      rw [he _ (hj hx),← (eq x hx).2,extend_conj]
    have hface : ⇑f '' (⇑j '' O.states) = ⇑j '' O.states := by
      ext y
      constructor
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact h.face.symm.subset ⟨moves R hf (hj hx),by rw [hav x hx,pad_outside,trace_zero]⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨X,hX,he'⟩ := (conjN_onto hu).symm.subset (ho.mapsTo hx)
        obtain ⟨z,hz,rfl⟩ := ho.surjOn hX
        exact ⟨_,⟨z,hz,rfl⟩,hr.states.injOn (moves R hf (hj hz)) (hj hx)
          (by rw [hav _ hz,he',(eq _ hx).2])⟩
    obtain ⟨g,hg,hg'⟩ := h.restrict f hf hface
    exact ⟨g,hg,fun x hx => pad_injective e
      (by rw [(eq _ (moves O hg hx)).2,← hg' x hx,hav x hx])⟩
  · intro g hg
    obtain ⟨f,hf,hf'⟩ := h.extendTest g hg
    obtain ⟨E,hE,he⟩ := hr.effect f hf
    exact ⟨block e E,block_effect e hE,fun x hx =>
      by rw [← hf' _ hx,he _ (hj hx),← (eq _ hx).2,probability]⟩
  · intro E hE
    obtain ⟨f,hf,hf'⟩ := hr.test _ (pad_effect e hE)
    obtain ⟨g,hg,hg'⟩ := h.restrictTest f hf
    exact ⟨g,hg,fun x hx =>
      by rw [← hg' _ hx,hf' _ (hj hx),← (eq _ hx).2,probability,block_pad]⟩

end
end FromAxioms.SelectedLevels
