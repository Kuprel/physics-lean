import FromAxioms.QuantumOperations

/-!
# The subspace clauses for the quantum family

The omitted outcomes have a single complementary projection. Use the
same inclusion for the face, the changes, and the tests.
-/
namespace FromAxioms.QuantumFaces
open Matrix QuantumOperations QuantumCone LevelFace AnyLevels ModelOperations
open StateAutomorphisms StateEffects UnitaryActions KadisonWigner SelectedLevels
open scoped ComplexOrder
noncomputable section

variable {N k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι ≃ Fin N)
  (e : Fin k ↪ ι)
local notation "A" => Matrix (Fin k) (Fin k) ℂ

theorem face_with_chart :
    ∃ j : Space k →ₗ[ℝ] Space N, (∀ x, chart d (j x) = padN e x.val) ∧
      LevelIdentification (family k) (family N) (chart d) e j := by
  let j := (chart d).leftInverse ∘ₗ padN e ∘ₗ (Submodule.subtype
    (Submodule.span ℝ (quantumSystem k).states))
  have eq (x : Space k) : chart d (j x) = padN e x.val := by
    have hh : (padN e x.val).IsHermitian := by
      rw [IsHermitian,pad_adj,((mem_span_iff _).mp x.property).eq]
    obtain ⟨y,hy⟩ := chart_full d hh
    change chart d ((chart d).leftInverse (padN e x.val)) = _
    rw [← hy, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (chart_inj d))]
  have mem {x : Space k} (hx : x ∈ (family k).states) : j x ∈ (family N).states :=
    (chart_mem d _).mp (by rw [eq]; exact pad_mem e hx)
  have hr := identifies_chart d
  have hs := identifies_chart (Equiv.refl (Fin k))
  refine ⟨j,eq,?_,?_,?_,?_,?_,?_⟩
  · intro x _ y _ he
    exact Subtype.ext (pad_injective e (by rw [← eq,← eq,he]))
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem hx,by rw [eq,pad_outside,trace_zero]⟩
    · rintro ⟨hy,ht⟩
      have h : chart d y ∈ levelsFace e := ⟨(chart_mem d y).mpr hy, ht⟩
      rw [levelsFace_eq] at h
      obtain ⟨X,hX,he⟩ := h
      let x : Space k := ⟨X,hermitian_mem_span hX.1.isHermitian⟩
      exact ⟨x,hX,chart_inj d ((eq x).trans he)⟩
  · intro g hg
    obtain ⟨U,hu,rfl⟩ := hg
    obtain ⟨f,hf,he⟩ := gate d (extend_unitary e hu)
    refine ⟨f,hf,fun x hx => chart_inj d ?_⟩
    rw [he,eq,extend_conj,eq]
    rfl
  · intro f hf hface
    obtain ⟨U,_,hu⟩ := change d hf
    have hm : Set.MapsTo (conjN (block e U)) (densities (Fin k)) (densities (Fin k)) := by
      intro X hX
      let x : Space k := ⟨X,hermitian_mem_span hX.1.isHermitian⟩
      obtain ⟨y,hy,he⟩ := hface.subset (show f (j x) ∈ ⇑f '' (⇑j '' (family k).states) from
        ⟨j x,⟨x,hX,rfl⟩,rfl⟩)
      change conjN (block e U) x.val ∈ _
      rw [← block_conj,← eq,← hu,← he,eq,block_pad]
      exact hy
    refine ⟨turn (block e U),⟨_,unitary_of_preserves hm,rfl⟩,fun x hx => ?_⟩
    obtain ⟨y,hy,he⟩ := hface.subset (show f (j x) ∈ ⇑f '' (⇑j '' (family k).states) from
      ⟨j x,⟨x,hx,rfl⟩,rfl⟩)
    rw [← he]
    congr 1
    apply Subtype.ext
    change y.val = conjN (block e U) x.val
    rw [← block_conj,← eq,← hu,← he,eq,block_pad]
  · intro g hg
    obtain ⟨E,hE,he⟩ := hs.effect g hg
    obtain ⟨f,hf,hf'⟩ := hr.test _ (pad_effect e hE)
    refine ⟨f,hf,fun x hx => ?_⟩
    rw [hf' _ (mem hx),eq,probability,block_pad,he x hx]
    rfl
  · intro f hf
    obtain ⟨E,hE,he⟩ := hr.effect f hf
    obtain ⟨g,hg,hg'⟩ := hs.test _ (block_effect e hE)
    refine ⟨g,hg,fun x hx => ?_⟩
    rw [he _ (mem hx),eq,probability,hg' x hx]
    rfl

theorem face :
    ∃ j : Space k →ₗ[ℝ] Space N, LevelIdentification (family k) (family N) (chart d) e j := by
  obtain ⟨j,_,h⟩ := face_with_chart d e
  exact ⟨j,h⟩

end
end FromAxioms.QuantumFaces
