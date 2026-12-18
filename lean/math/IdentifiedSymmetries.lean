import math.MeasuredSymmetries
import math.QuantumTheory

namespace Theory
noncomputable section
open Matrix Set ModelOperations StateAutomorphisms KadisonWigner
open scoped ComplexOrder

namespace MeasuredSymmetries
variable {V : Type} [AddCommGroup V] [Module ℝ V] {P : Operations V}
  {ι : Type} [Fintype ι] {C : V →ᵃ[ℝ] Matrix ι ι ℂ} {f : V → V}
local notation "M" => Matrix ι ι ℂ

/-- Conversely any linear symmetry of the matrix states acts on the
original preparations, even when the chart has no global inverse. -/
theorem pullback (convex : Convex ℝ P.states) (chart : BijOn C P.states (densities ι))
    (Φ : M →ₗ[ℝ] M) (onto : ⇑Φ '' densities ι = densities ι) :
    ∃ f, Symmetry P f ∧ ∀ x ∈ P.states, C (f x) = Φ (C x) := by
  let f := fun x => Function.invFunOn C P.states (Φ (C x))
  have read (x) (hx : x ∈ P.states) : f x ∈ P.states ∧ C (f x) = Φ (C x) := by
    obtain ⟨y,hy,eq⟩ := chart.surjOn (auto_mem onto (chart.mapsTo hx))
    unfold f
    rw [← eq,chart.invOn_invFunOn.1 hy]
    exact ⟨hy,rfl⟩
  refine ⟨f,⟨?_,?_⟩,fun x hx => (read x hx).2⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (read x hx).1
    · intro y hy
      obtain ⟨X,hX,eq⟩ := onto.symm.subset (chart.mapsTo hy)
      obtain ⟨x,hx,rfl⟩ := chart.surjOn hX
      exact ⟨x,hx,chart.injOn (read x hx).1 hy ((read x hx).2.trans eq)⟩
  · intro x hx y hy a b ha hb hab
    have hz := convex hx hy ha hb hab
    apply chart.injOn (read _ hz).1 (convex (read x hx).1 (read y hy).1 ha hb hab)
    rw [(read _ hz).2,mix_chart _ x y hab,mix_chart _ (f x) (f y) hab,
      (read x hx).2,(read y hy).2,map_add,map_smul,map_smul]

variable [DecidableEq ι]

/-- Both orientations occur as symmetries of the state set. Only the
first will be needed to describe the laboratory controls. -/
theorem both_forms (convex : Convex ℝ P.states) (chart : BijOn C P.states (densities ι))
    {U : M} (hu : Uᴴ * U = 1) :
    (∃ f, Symmetry P f ∧ ∀ x ∈ P.states, C (f x) = conjN U (C x)) ∧
    (∃ f, Symmetry P f ∧ ∀ x ∈ P.states, C (f x) = conjN U (C x)ᵀ) := by
  refine ⟨pullback convex chart _ (conjN_onto hu),?_⟩
  let T := (StateExtension.trans ι).restrictScalars ℝ
  apply pullback convex chart (conjN U ∘ₗ T)
  change (⇑(conjN U) ∘ (fun A : M => Aᵀ)) '' densities ι = _
  rw [image_comp,transpose_densities,conjN_onto hu]

/-- Transport through a chart on the state sets only. The linear extension
is derived from mixtures and its range on density matrices is exact. -/
theorem transport (convex : Convex ℝ P.states) (chart : BijOn C P.states (densities ι)) (hf : Symmetry P f) :
    ∃ Φ : M →ₗ[ℝ] M, ⇑Φ '' densities ι = densities ι ∧
      ∀ x ∈ P.states, Φ (C x) = C (f x) := by
  let g := fun X => C (f (Function.invFunOn C P.states X))
  have read (x) (hx : x ∈ P.states) : g (C x) = C (f x) := by
    unfold g
    rw [chart.invOn_invFunOn.1 hx]
  have mix : StateExtension.Mixtures g := by
    constructor
    · intro X hX
      obtain ⟨x,hx,rfl⟩ := chart.surjOn hX
      rw [read x hx]
      exact chart.mapsTo (hf.valid hx)
    · intro X Y hX hY a b ha hb hab
      obtain ⟨x,hx,rfl⟩ := chart.surjOn hX
      obtain ⟨y,hy,rfl⟩ := chart.surjOn hY
      rw [read x hx,read y hy,← mix_chart C x y hab,read _ (convex hx hy ha hb hab),
        hf.mix x hx y hy a b ha hb hab,mix_chart _ _ _ hab]
  obtain ⟨Φ,⟨agree,_,_⟩,_⟩ := StateExtension.extension mix
  let L := Φ.restrictScalars ℝ
  have step (x) (hx : x ∈ P.states) : L (C x) = C (f x) :=
    (agree _ (chart.mapsTo hx)).trans (read x hx)
  refine ⟨L,?_,step⟩
  apply Subset.antisymm
  · rintro _ ⟨X,hX,rfl⟩
    obtain ⟨x,hx,rfl⟩ := chart.surjOn hX
    rw [step _ hx]
    exact chart.mapsTo (hf.valid hx)
  · intro X hX
    obtain ⟨x,hx,rfl⟩ := chart.surjOn hX
    obtain ⟨y,hy,rfl⟩ := hf.onto.symm.subset hx
    exact ⟨_,chart.mapsTo hy,step _ hy⟩

theorem classify (convex : Convex ℝ P.states) (chart : BijOn C P.states (densities ι)) (hf : Symmetry P f) :
    Classified P C f := by
  obtain ⟨Φ,onto,read⟩ := transport convex chart hf
  refine ⟨⟨hf.valid,?_,hf.onto.symm.subset⟩,?_,?_⟩
  · intro x hx y hy eq
    apply chart.injOn hx hy
    apply auto_injOn onto (chart.mapsTo hx) (chart.mapsTo hy)
    rw [read _ hx,read _ hy,eq]
  · intro x hx y hy
    rw [← read _ hx,← read _ hy]
    exact auto_keeps_overlap onto _ (chart.mapsTo hx) _ (chart.mapsTo hy)
  · obtain ⟨U,hu,h⟩ := eq_conj_or_conj_transpose Φ onto
    refine ⟨U,hu,?_⟩
    rcases h with h|h
    · exact Or.inl fun x hx => (read x hx).symm.trans (h _ (chart.mapsTo hx).1.isHermitian)
    · exact Or.inr fun x hx => (read x hx).symm.trans (h _ (chart.mapsTo hx).1.isHermitian)
end MeasuredSymmetries

namespace FiniteData
open MeasuredSymmetries StateCount QuantumTheory
variable {F : ℕ → System.{0}} (O : Family F)

/-- After reconstruction, one chart at each size works simultaneously
for all state symmetries and for the test of physical availability. -/
theorem finite_automorphisms (N : ℕ) (hn : 1 ≤ N)
    (model : Reconstructed O N) (convex : Convex ℝ (O N).states) :
    ∃ L : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ, Identifies (O N) L ∧
      (2 ≤ N → ∃ f, Symmetry (O N) f ∧ ¬ Available (O N) f) ∧
      ∀ f, Symmetry (O N) f → Classified (O N) L.toAffineMap f ∧
        (Available (O N) f ↔ ∃ U, Uᴴ * U = 1 ∧ ∀ x ∈ (O N).states, L (f x) = conjN U (L x)) ∧
        (2 ≤ N → ∀ U, Uᴴ * U = 1 → (∀ x ∈ (O N).states, L (f x) = conjN U (L x)ᵀ) →
          ¬ Available (O N) f) := by
  obtain ⟨L,hL⟩ := model
  refine ⟨L,hL,?_,fun f hf => ⟨classify (C := L.toAffineMap) convex hL.states hf,
    available_iff hL hf,?_⟩⟩
  · intro h₂
    let _ : Nontrivial (Fin N) := ⟨⟨⟨0,hn⟩,⟨1,h₂⟩,by simp⟩⟩
    have hu : (1 : Matrix (Fin N) (Fin N) ℂ)ᴴ * 1 = 1 := by simp
    obtain ⟨f,hf,eq⟩ := (both_forms (C := L.toAffineMap) convex hL.states hu).2
    exact ⟨f,hf,no_transpose (f := f) hL hu eq⟩
  intro h₂ U hu ht
  let _ : Nontrivial (Fin N) := ⟨⟨⟨0,hn⟩,⟨1,h₂⟩,by simp⟩⟩
  exact no_transpose hL hu ht
end FiniteData
end
end Theory
