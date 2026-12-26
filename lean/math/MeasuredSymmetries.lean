import math.FiniteQubit
import math.StateExtension

/-!
# Symmetries of the measured preparations

A function on preparations need only respect binary mixtures and map the
state set onto itself. No action on matrices or on unnormalized inputs
is supplied. First apply the classification to the measured pair, before
register reconstruction. After reconstruction, distinguish the available
controls from the larger group of state symmetries at every finite size.
-/

namespace Theory
noncomputable section
open Matrix Set ModelOperations StateAutomorphisms KadisonWigner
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
theorem mix_chart (C : V →ᵃ[ℝ] M) (x y : V) {a b : ℝ} (hab : a+b = 1) :
    C (a • x + b • y) = a • C x + b • C y := by
  have h (v : V) : C v = C.linear v + C 0 := by
    simpa only [vadd_eq_add,add_zero] using C.map_vadd 0 v
  rw [h _,h x,h y,map_add,map_smul,map_smul,smul_add,smul_add,
    add_add_add_comm (a • C.linear x) (a • C 0),← add_smul,hab,one_smul]

variable [DecidableEq ι]

/-- One unitary and one orientation for the entire experiment. -/
structure Classified (P : Operations V) (C : V →ᵃ[ℝ] M) (f : V → V) : Prop where
  bijective : BijOn f P.states P.states
  overlap : ∀ x ∈ P.states, ∀ y ∈ P.states, (C (f x) * C (f y)).trace = (C x * C y).trace
  form : ∃ U : M, Uᴴ * U = 1 ∧
    ((∀ x ∈ P.states, C (f x) = U * C x * Uᴴ) ∨
     (∀ x ∈ P.states, C (f x) = U * (C x)ᵀ * Uᴴ))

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
    (show star (v i) ⬝ᵥ v i = 1 by rw [hv,ite_eq_left rfl])))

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
end
end Theory
