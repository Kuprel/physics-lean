import FromAxioms.OperationalFaces
import FromAxioms.SwapCnot

/-!
# Extending a change while preserving an intermediate face

Restrict a physical pair operation to the bit by A18. Extend back in
two steps by A17, through the face excluding 00. This supplies the
precise extension used in SwapCnot when the nested embeddings are
calibrated to the indicated faces.
-/
namespace FromAxioms.PairExtensions
noncomputable section
open Set ModelOperations SourceNode OperationalFaces ThreeDimensions SwapCnot

variable {V U W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] {L : Operations V} {M : Operations U} {R : Operations W}
    {i : V →ₗ[ℝ] U} {j : U →ₗ[ℝ] W}

theorem nested (inclusion : MapsTo i L.states M.states)
    (inner : A17 L M i) (outer : A17 M R j) (restrict : A18 L R (j ∘ₗ i))
    {f : Module.End ℝ W} (hf : f ∈ R.changes)
    (fix : ⇑f '' (⇑(j ∘ₗ i) '' L.states) = ⇑(j ∘ₗ i) '' L.states) :
    ∃ g ∈ R.changes, ⇑g '' (⇑j '' M.states) = ⇑j '' M.states ∧
      EqOn g f (⇑(j ∘ₗ i) '' L.states) := by
  obtain ⟨a,ha,hf'⟩ := restrict f hf fix
  obtain ⟨b,hb,hb'⟩ := inner a ha
  obtain ⟨g,hg,hg'⟩ := outer b hb
  refine ⟨g,hg,stabilizes hb hg',?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [hf' x hx,LinearMap.comp_apply,LinearMap.comp_apply,hg' _ (inclusion hx),hb' _ hx]

/-- A calibrated pair chart relates the physically available actions to
their displayed coordinate matrices in both directions. -/
structure Presentation (R : Operations W) (C : W → Pair 2)
    (G : Set (Module.End ℝ (Pair 2))) : Prop where
  faithful : InjOn C R.states
  decode : ∀ h ∈ G, ∃ f ∈ R.changes, ∀ x ∈ R.states, h (C x) = C (f x)
  encode : ∀ f ∈ R.changes, ∃ h ∈ G, ∀ x ∈ R.states, h (C x) = C (f x)

variable {C : W → Pair 2} {G : Set (Module.End ℝ (Pair 2))} {S : Set (Pair 2)}

theorem extension (chart : Presentation R C G)
    (into : MapsTo j M.states R.states) (outer : A17 M R j)
    (big : C '' (⇑j '' M.states) = never00 S)
    (small : ∀ a, a = pole 2 ∨ a = -pole 2 →
      ∃ k : V →ₗ[ℝ] U, MapsTo k L.states M.states ∧ A17 L M k ∧ A18 L R (j ∘ₗ k) ∧
        C '' (⇑(j ∘ₗ k) '' L.states) = twoFace S a) :
    Extends S G := by
  intro a ha h hh fix
  obtain ⟨i,hi,inner,restrict,e⟩ := small a ha
  obtain ⟨f,hf,hf'⟩ := chart.decode h hh
  let K := ⇑(j ∘ₗ i) '' L.states
  have sub : K ⊆ R.states := (into.comp hi).image_subset
  have preserve : ⇑f '' K = K := by
    apply chart.faithful.image (show ⇑f '' K ⊆ R.states from
      image_subset_iff.mpr (fun _ hx => moves R hf (sub hx))) sub
    calc
      _ = ⇑h '' (C '' K) := by
        rw [← image_comp C f K,← image_comp h C K]
        exact image_congr fun x hx => (hf' x (sub hx)).symm
      _ = _ := by rw [show C '' K = twoFace S a from e,fix]
  obtain ⟨g,hg,pres,agree⟩ := nested hi inner outer restrict hf preserve
  obtain ⟨d,hd,hd'⟩ := chart.encode g hg
  refine ⟨d,hd,?_,?_⟩
  · rw [← big]
    rintro _ ⟨x,hx,rfl⟩
    rw [hd' _ (into.image_subset hx)]
    exact mem_image_of_mem C (pres.subset (mem_image_of_mem _ hx))
  · rw [← e]
    rintro _ ⟨x,hx,rfl⟩
    rw [hd' _ (sub hx),hf' _ (sub hx),agree hx]

end
end FromAxioms.PairExtensions
