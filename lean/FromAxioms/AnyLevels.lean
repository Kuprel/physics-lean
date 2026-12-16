import FromAxioms.LevelFace
import FromAxioms.ManyBits

/-!
# States, changes and effects on a face of any size

The subspace principle identifies a system with a selected face. It
matches its changes with the restrictions of ambient changes preserving
the face, and its tests with restrictions of ambient tests. No choice of
an extension away from the normalized states affects the answer.
-/
namespace FromAxioms.AnyLevels
open Matrix LevelFace ManyBits UnitaryActions KadisonWigner StateAutomorphisms StateEffects
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
local notation "A" => Matrix α α ℂ
local notation "B" => Matrix β β ℂ

theorem unitary_of_preserves {U : A} (h : Set.MapsTo (conjN U) (densities α) (densities α)) :
    Uᴴ * U = 1 := by
  have he (v : α → ℂ) (hv : star v ⬝ᵥ v = 1) :
      (Uᴴ * U * Universal.ketbra v v).trace = 1 := by
    rw [← trace_mul_cycle U _ Uᴴ]
    exact (h (ketbra_mem hv)).2
  have hh := (posSemidef_conjTranspose_mul_self U).isHermitian
  apply le_antisymm
  · apply Matrix.le_iff.mpr
    apply positive_of_pure (PosSemidef.one.isHermitian.sub hh)
    intro v hv
    rw [sub_mul,one_mul,trace_sub,he v hv,(ketbra_mem hv).2,sub_self,Complex.zero_re]
  · apply Matrix.le_iff.mpr
    apply positive_of_pure (hh.sub PosSemidef.one.isHermitian)
    intro v hv
    rw [sub_mul,one_mul,trace_sub,he v hv,(ketbra_mem hv).2,sub_self,Complex.zero_re]

variable (e : α ↪ β)

theorem restrict_unitary {W : B} {f : A → A}
    (hf : Set.MapsTo f (densities α) (densities α))
    (h : ∀ X ∈ densities α, conjN W (padN e X) = padN e (f X)) :
    (block e W)ᴴ * block e W = 1 ∧ Set.EqOn f (conjN (block e W)) (densities α) := by
  have he : Set.EqOn f (conjN (block e W)) (densities α) := by
    intro X hx
    rw [← block_conj,h X hx,block_pad]
  exact ⟨unitary_of_preserves (by intro X hx; rw [← he hx]; exact hf hx),he⟩

theorem preserves_face {g : B → B} {u : A → A}
    (hu : u '' densities α = densities α)
    (hg : ∀ X ∈ densities α, g (padN e X) = padN e (u X)) :
    g '' levelsFace e = levelsFace e := by
  have he : Set.EqOn (g ∘ padN e) (padN e ∘ u) (densities α) := fun X hx => hg X hx
  rw [levelsFace_eq, ← Set.image_comp, he.image_eq, Set.image_comp,hu]

/-- Both clauses of the subspace conditions for changes, in the selected coordinates. -/
structure SubspaceChangesN (S : Set A) (H : Set (A → A)) (G : Set (B → B)) : Prop where
  extend : ∀ f ∈ H, Set.MapsTo f S S ∧ ∃ g ∈ G, ∀ X ∈ S, g (padN e X) = padN e (f X)
  restrict : ∀ g ∈ G, g '' (⇑(padN e) '' S) = ⇑(padN e) '' S →
    ∃ f ∈ H, ∀ X ∈ S, g (padN e X) = padN e (f X)

structure SubspaceEffects (S : Set A) (F : Set (A → ℝ)) (E : Set (B → ℝ)) : Prop where
  extend : ∀ f ∈ F, ∃ g ∈ E, ∀ X ∈ S, g (padN e X) = f X
  restrict : ∀ g ∈ E, ∃ f ∈ F, ∀ X ∈ S, g (padN e X) = f X

theorem levelsFace_changes {H : Set (A → A)} {G : Set (B → B)}
    (h : SubspaceChangesN e (densities α) H G) (hg : ExactGroup G) : ExactGroup H := by
  constructor
  · intro U hu
    obtain ⟨g,hg',he⟩ := hg.1 _ (extend_unitary e hu)
    have he' (X : A) (hx : X ∈ densities α) :
        g (padN e X) = padN e (conjN U X) :=
      (he (pad_mem e hx)).trans (extend_conj e U X)
    have ho := preserves_face e (conjN_onto hu) he'
    rw [levelsFace_eq] at ho
    obtain ⟨f,hf,hf'⟩ := h.restrict g hg' ho
    exact ⟨f,hf,fun X hx => pad_injective e ((hf' X hx).symm.trans (he' X hx))⟩
  · intro f hf
    obtain ⟨hm,g,hg',he⟩ := h.extend f hf
    obtain ⟨W,_,hw⟩ := hg.2 _ hg'
    exact ⟨block e W,restrict_unitary e hm (fun X hx => (hw (pad_mem e hx)).symm.trans (he X hx))⟩

theorem levelsFace_effects {F : Set (A → ℝ)} {E : Set (B → ℝ)}
    (h : SubspaceEffects e (densities α) F E) (he : ExactEffects E) : ExactEffects F := by
  constructor
  · intro f hf
    obtain ⟨g,hg,hg'⟩ := h.extend f hf
    obtain ⟨Y,hy,hy'⟩ := he.1 g hg
    exact ⟨block e Y,block_effect e hy,fun X hx => by
      rw [← hg' X hx,hy' (pad_mem e hx),probability]⟩
  · intro X hx
    obtain ⟨g,hg,hg'⟩ := he.2 _ (pad_effect e hx)
    obtain ⟨f,hf,hf'⟩ := h.restrict g hg
    exact ⟨f,hf,fun Y hy => by rw [← hf' Y hy,hg' (pad_mem e hy),probability,block_pad]⟩

end
end FromAxioms.AnyLevels
