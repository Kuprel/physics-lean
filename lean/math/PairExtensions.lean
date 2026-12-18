import math.OperationalFaces

/-!
# Extending a change while preserving an intermediate face

Restrict a physical pair operation to the bit by restriction to the face. Extend back in
two steps, through the face excluding 00. This supplies the
precise extension used in SwapCnot when the nested embeddings are
calibrated to the indicated faces.
-/
namespace Theory.PairExtensions
noncomputable section
open Set ModelOperations OperationalFaces ThreeDimensions SwapCnot

variable {V U W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] {L : Operations V} {M : Operations U} {R : Operations W}
    {i : V →ₗ[ℝ] U} {j : U →ₗ[ℝ] W}

/-- A calibrated pair chart relates the physically available actions to
their displayed coordinate matrices in both directions. -/
structure Presentation (R : Operations W) (C : W → Pair 2)
    (G : Set (Module.End ℝ (Pair 2))) : Prop where
  faithful : InjOn C R.states
  decode : ∀ h ∈ G, ∃ f ∈ R.changes, ∀ x ∈ R.states, h (C x) = C (f x)
  encode : ∀ f ∈ R.changes, ∃ h ∈ G, ∀ x ∈ R.states, h (C x) = C (f x)
variable {C : W → Pair 2} {G : Set (Module.End ℝ (Pair 2))} {S : Set (Pair 2)}

/-- Transfer a stabilizer extension through a chart that is faithful only
on the state set. The small and large faces need not have ambient linear
inverses or be invariant under all changes. -/
theorem transfer (chart : Presentation R C G)
    {U₀ : Set W} (into : U₀ ⊆ R.states) (big : C '' U₀ = never00 S)
    (small : ∀ a, a = pole 2 ∨ a = -pole 2 → ∃ K ⊆ U₀, C '' K = twoFace S a ∧
      ∀ f ∈ R.changes, ⇑f '' K = K →
        ∃ g ∈ R.changes, ⇑g '' U₀ = U₀ ∧ EqOn g f K) :
    Extends S G := by
  intro a ha h hh fix
  obtain ⟨K,sub',e,extend⟩ := small a ha
  obtain ⟨f,hf,hf'⟩ := chart.decode h hh
  have sub := sub'.trans into
  have preserve : ⇑f '' K = K := by
    apply chart.faithful.image (show ⇑f '' K ⊆ R.states from
      image_subset_iff.mpr (fun _ hx => moves R hf (sub hx))) sub
    calc
      _ = ⇑h '' (C '' K) := by
        rw [← image_comp C f K,← image_comp h C K]
        exact image_congr fun x hx => (hf' x (sub hx)).symm
      _ = _ := by rw [e,fix]
  obtain ⟨g,hg,pres,agree⟩ := extend f hf preserve
  obtain ⟨d,hd,hd'⟩ := chart.encode g hg
  refine ⟨d,hd,?_,?_⟩
  · rw [← big]
    rintro _ ⟨x,hx,rfl⟩
    rw [hd' _ (into hx)]
    exact mem_image_of_mem C (pres.subset (mem_image_of_mem _ hx))
  · rw [← e]
    rintro _ ⟨x,hx,rfl⟩
    rw [hd' _ (sub hx),hf' _ (sub hx),agree hx]
end
end Theory.PairExtensions
