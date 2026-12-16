import FromAxioms.FiniteQubit
import FromAxioms.StateExtension

/-!
# Symmetries of the measured preparations

A function on preparations need only respect binary mixtures and map the
state set onto itself. No action on matrices or on unnormalized inputs
is supplied. First apply the classification to the measured pair, before
register reconstruction. After reconstruction, distinguish the available
controls from the larger group of state symmetries at every finite size.
-/

namespace FromAxioms
noncomputable section
open Matrix Set ModelOperations StateAutomorphisms KadisonWigner SourceNode
open scoped ComplexOrder

namespace MeasuredSymmetries
variable {V : Type} [AddCommGroup V] [Module ℝ V] {P : Operations V}
  {ι : Type} [Fintype ι] {C : V →ᵃ[ℝ] Matrix ι ι ℂ} {f : V → V}
local notation "M" => Matrix ι ι ℂ

/-- Both requirements concern only preparations. In particular injectivity
and an inverse are conclusions. -/
structure Symmetry (P : Operations V) (f : V → V) : Prop where
  onto : f '' P.states = P.states
  mix : ∀ x ∈ P.states, ∀ y ∈ P.states, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    f (a • x + b • y) = a • f x + b • f y

theorem control {g} (hg : g ∈ P.changes) : Symmetry P g := by
  refine ⟨P.onto _ hg,?_⟩
  intro x _ y _ a b _ _ _
  rw [map_add,map_smul,map_smul]

theorem Symmetry.valid (hf : Symmetry P f) : MapsTo f P.states P.states :=
  fun x hx => hf.onto.subset ⟨x,hx,rfl⟩

omit [Fintype ι] in
private theorem mix_chart (C : V →ᵃ[ℝ] M) (x y : V) {a b : ℝ} (hab : a+b = 1) :
    C (a • x + b • y) = a • C x + b • C y := by
  have h (v : V) : C v = C.linear v + C 0 := by
    simpa only [vadd_eq_add,add_zero] using C.map_vadd 0 v
  rw [h _,h x,h y,map_add,map_smul,map_smul,smul_add,smul_add,
    add_add_add_comm (a • C.linear x) (a • C 0),← add_smul,hab,one_smul]

/-- Conversely any linear symmetry of the matrix states acts on the
original preparations, even when the chart has no global inverse. -/
theorem pullback (a1 : A1 P) (chart : BijOn C P.states (densities ι))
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
    have hz := a1 hx hy ha hb hab
    apply chart.injOn (read _ hz).1 (a1 (read x hx).1 (read y hy).1 ha hb hab)
    rw [(read _ hz).2,mix_chart _ x y hab,mix_chart _ (f x) (f y) hab,
      (read x hx).2,(read y hy).2,map_add,map_smul,map_smul]

variable [DecidableEq ι]

/-- Both orientations occur as symmetries of the state set. Only the
first will be needed to describe the laboratory controls. -/
theorem both_forms (a1 : A1 P) (chart : BijOn C P.states (densities ι))
    {U : M} (hu : Uᴴ * U = 1) :
    (∃ f, Symmetry P f ∧ ∀ x ∈ P.states, C (f x) = conjN U (C x)) ∧
    (∃ f, Symmetry P f ∧ ∀ x ∈ P.states, C (f x) = conjN U (C x)ᵀ) := by
  refine ⟨pullback a1 chart _ (conjN_onto hu),?_⟩
  let T := (StateExtension.trans ι).restrictScalars ℝ
  apply pullback a1 chart (conjN U ∘ₗ T)
  change (⇑(conjN U) ∘ (fun A : M => Aᵀ)) '' densities ι = _
  rw [image_comp,transpose_densities,conjN_onto hu]

/-- Transport through a chart on the state sets only. The linear extension
is derived from mixtures and its range on density matrices is exact. -/
theorem transport (a1 : A1 P) (chart : BijOn C P.states (densities ι)) (hf : Symmetry P f) :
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
      rw [read x hx,read y hy,← mix_chart C x y hab,read _ (a1 hx hy ha hb hab),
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

/-- One unitary and one orientation for the entire experiment. -/
structure Classified (P : Operations V) (C : V →ᵃ[ℝ] M) (f : V → V) : Prop where
  bijective : BijOn f P.states P.states
  overlap : ∀ x ∈ P.states, ∀ y ∈ P.states, (C (f x) * C (f y)).trace = (C x * C y).trace
  form : ∃ U : M, Uᴴ * U = 1 ∧
    ((∀ x ∈ P.states, C (f x) = U * C x * Uᴴ) ∨
     (∀ x ∈ P.states, C (f x) = U * (C x)ᵀ * Uᴴ))

theorem classify (a1 : A1 P) (chart : BijOn C P.states (densities ι)) (hf : Symmetry P f) :
    Classified P C f := by
  obtain ⟨Φ,onto,read⟩ := transport a1 chart hf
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

/-- Whether a control of the laboratory agrees with a proposed action on
all preparations. There is no requirement on other vectors. -/
def Available (P : Operations V) (f : V → V) : Prop :=
  ∃ g ∈ P.changes, ∀ x ∈ P.states, g x = f x

variable {L : V →ₗ[ℝ] Matrix ι ι ℂ}

/-- In a reconstructed laboratory the first orientation is exactly the
implementable one. The two directions use the two control laws. -/
theorem available_iff (model : Identifies P L) (hf : Symmetry P f) :
    Available P f ↔ ∃ U : M, Uᴴ * U = 1 ∧ ∀ x ∈ P.states, L (f x) = conjN U (L x) := by
  constructor
  · rintro ⟨g,hg,eq⟩
    obtain ⟨U,hu,h⟩ := model.change g hg
    exact ⟨U,hu,fun x hx => (congrArg L (eq x hx)).symm.trans (h x hx)⟩
  · rintro ⟨U,hu,h⟩
    obtain ⟨g,hg,eq⟩ := model.gate U hu
    exact ⟨g,hg,fun x hx => model.states.injOn (moves P hg hx) (hf.valid hx)
      ((eq x hx).trans (h x hx).symm)⟩

/-- At dimension at least two even a change of basis cannot turn the
transpose branch into an available control. -/
theorem no_transpose [Nontrivial ι] (model : Identifies P L)
    {U : M} (hu : Uᴴ * U = 1) (ht : ∀ x ∈ P.states, L (f x) = conjN U (L x)ᵀ) :
    ¬ Available P f := by
  rintro ⟨g,hg,eq⟩
  obtain ⟨W,hw,h⟩ := model.change g hg
  have agree (A : M) (ha : A ∈ densities ι) : conjN W A = conjN U Aᵀ := by
    obtain ⟨x,hx,rfl⟩ := model.states.surjOn ha
    rw [← h x hx,eq x hx,ht x hx]
  apply conj_ne_conj_transpose hw hu
  intro A ha
  change conjN W A = conjN U Aᵀ
  obtain ⟨v,p,hv,rfl⟩ := spectral ha
  simp only [map_sum,map_smul,transpose_sum,transpose_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (p i • ·) (agree _ (ketbra_mem
    (show star (v i) ⬝ᵥ v i = 1 by rw [hv,if_pos rfl])))

open ThreeDimensions TwoBits PairPauli

/-- Pauli reconstruction in the chosen orientation is bijective on the
allowed lists of readings, including mixed preparations. -/
theorem pauli_chart : BijOn pairAffine qubitPairs (densities PairWigner.Index) := by
  refine ⟨?_,?_,?_⟩
  · intro ω hω
    refine ⟨(mem_qubitPairs_iff (pairMatrix_isHermitian ω) (trace_pairMatrix ω)).mp ?_,
      trace_pairMatrix ω⟩
    rwa [blochPair_pairMatrix]
  · intro x _ y _ eq
    exact Function.LeftInverse.injective (f := pairMatrix) (g := blochPair)
      blochPair_pairMatrix eq
  · intro X hX
    refine ⟨blochPair X,⟨X,hX,rfl⟩,?_⟩
    exact eq_of_blochPair_eq (pairMatrix_isHermitian _) hX.1.isHermitian
      ((trace_pairMatrix _).trans hX.2.symm) (blochPair_pairMatrix _)

end MeasuredSymmetries

namespace FiniteData
open MeasuredSymmetries StateCount QuantumTheory
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
open Laboratory Reconstruction ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable (a1 : A1.weighted O d) (a4 : A4.marginals O d)
    (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
    {n : ℕ} (p : Fin n → (O 2).effects) (distinct : A7.distinct O)
    (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
    (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)
    (a2 : A2.inverse (O 4)) (a3 : ∀ n, 1 ≤ n → A3 (O n))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A6 (O (k*2)) (JointOutcomes.table (labs O d a1 a4 a5 a6 a9) hk (by decide) e f))
    (grouping : A6.complete O)
    (a10 : A10.centered O (reference O d a1 a4 a5 a6 a9 p distinct a7 a8))
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (pairMotion : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → A11 (PairOperators.linear (s.model.changes K))
        (s.model.states K) (fun _ => ()))
    (a12 : A12 (O 2)) (a13 : A13.sites (tables (labs O d a1 a4 a5 a6 a9)) O)
    (a14 : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → ∀ J, PairGates.Orientation J →
        ⇑J '' s.model.states K = TwoBits.qubitPairs →
        A14 (tables s.m.L) (observed s.m.D)
          (SiteAxes.sites s.m.reduction.chart s.m.reduction.shape.2 K J)
          (s.model.changes K) J)
    (omissions : TestExtension.Subspaces O) (nested : A18.nested O)

include F O d a1 a4 a5 a6 a9 n p distinct a7 a8 a2 a3 cells a10 bitMotion
  pairMotion a12 a13 omissions nested

/-- Before register reconstruction, classify every mixture-preserving
surjection on the original measured pair. All changes use the same chart.
This step requires neither register access nor the classification of gates. -/
theorem pair_automorphisms :
    ∃ C : (F 4).Space →ᵃ[ℝ] PairWigner.Mat,
      BijOn C (O 4).states (densities PairWigner.Index) ∧
      (∀ f, Symmetry (O 4) f → Classified (O 4) C f) ∧
      ∀ U, Uᴴ * U = 1 →
        (∃ f, Symmetry (O 4) f ∧ ∀ x ∈ (O 4).states, C (f x) = conjN U (C x)) ∧
        (∃ f, Symmetry (O 4) f ∧ ∀ x ∈ (O 4).states, C (f x) = conjN U (C x)ᵀ) := by
  obtain ⟨s,orig,_,K,J,_,_,hj,_⟩ := pair_trace_rule O d a1 a4 a5 a6 a9 p distinct a7 a8
    a2 a3 cells a10 bitMotion a12 a13 omissions nested pairMotion
  let T := PairTables.pairTriple s.m.reduction.chart (Laboratory.pair s.m.L) K
  have states := (congrArg (fun R : Family F => (R 4).states) orig.symm).trans s.normalized_pair
  have ht : BijOn T (O 4).states (s.model.states K) := by
    apply (congrArg (fun S => BijOn T S (s.model.states K)) states).mpr
    exact ⟨fun x hx => ⟨x,hx,rfl⟩,PairTables.pairTriple_injOn _ _ _,Subset.rfl⟩
  have hj' : BijOn J (s.model.states K) TwoBits.qubitPairs :=
    ⟨fun _ hx => hj.subset ⟨_,hx,rfl⟩,J.injective.injOn,hj.symm.subset⟩
  let C := PairPauli.pairAffine.comp (J.toLinearMap.toAffineMap.comp T.toAffineMap)
  have chart : BijOn C (O 4).states (densities PairWigner.Index) :=
    pauli_chart.comp (hj'.comp ht)
  exact ⟨C,chart,fun _ => classify (mixture O d 4 a1) chart,
    fun _ => both_forms (mixture O d 4 a1) chart⟩

include grouping a14

/-- After reconstruction, one chart at each size works simultaneously
for all state symmetries and for the test of physical availability. -/
theorem finite_automorphisms (N : ℕ) (hn : 1 ≤ N) :
    ∃ L : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ, Identifies (O N) L ∧
      (2 ≤ N → ∃ f, Symmetry (O N) f ∧ ¬ Available (O N) f) ∧
      ∀ f, Symmetry (O N) f → Classified (O N) L.toAffineMap f ∧
        (Available (O N) f ↔ ∃ U, Uᴴ * U = 1 ∧ ∀ x ∈ (O N).states, L (f x) = conjN U (L x)) ∧
        (2 ≤ N → ∀ U, Uᴴ * U = 1 → (∀ x ∈ (O N).states, L (f x) = conjN U (L x)ᵀ) →
          ¬ Available (O N) f) := by
  obtain ⟨L,hL⟩ := (finite_quantum_reconstruction O d a1 a4 a5 a6 a9 p distinct
    a7 a8 a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested).2 N hn
  refine ⟨L,hL,?_,fun f hf => ⟨classify (C := L.toAffineMap) (mixture O d N a1) hL.states hf,
    available_iff hL hf,?_⟩⟩
  · intro h₂
    let _ : Nontrivial (Fin N) := ⟨⟨⟨0,hn⟩,⟨1,h₂⟩,by simp⟩⟩
    have hu : (1 : Matrix (Fin N) (Fin N) ℂ)ᴴ * 1 = 1 := by simp
    obtain ⟨f,hf,eq⟩ := (both_forms (C := L.toAffineMap) (mixture O d N a1) hL.states hu).2
    exact ⟨f,hf,no_transpose (f := f) hL hu eq⟩
  intro h₂ U hu ht
  let _ : Nontrivial (Fin N) := ⟨⟨⟨0,hn⟩,⟨1,h₂⟩,by simp⟩⟩
  exact no_transpose hL hu ht

end FiniteData
end
end FromAxioms
