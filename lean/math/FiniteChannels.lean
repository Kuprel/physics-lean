import math.FiniteLaboratories
import math.FiniteRecords
import math.Stinespring
import math.Cloning

/-!
# Channels and copying for the original finite preparations

Start with a function on preparations, with no matrix map supplied.
Choose a product labeling for an input-sized reference. Positivity on
the preparations of that one joint laboratory tests complete positivity.
This labeling describes an encoded pair. Matching a separately specified
pair of physical ports to it is a different question.
-/
namespace Theory
noncomputable section
open Matrix Set StateCount ModelOperations QuantumTheory
open StateAutomorphisms QuantumChannels Composite Universal
open scoped Kronecker ComplexOrder

namespace FiniteChannels
variable {V W U : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U]
    {n m : Type} [Fintype n] [Fintype m]
    {P : Operations V} {Q : Operations W} {R : Operations U}
    {C : V →ₗ[ℝ] Matrix n n ℂ} {D : W →ₗ[ℝ] Matrix m m ℂ}
    {J : U →ₗ[ℝ] Matrix (n × n) (n × n) ℂ}

/-- Preserve unrecorded random choices on physical inputs only. -/
structure Process (P : Operations V) (Q : Operations W) (f : V → W) : Prop where
  valid : MapsTo f P.states Q.states
  mix : ∀ x ∈ P.states, ∀ y ∈ P.states, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    f (a • x + b • y) = a • f x + b • f y

/-- The action on actual preparations, expressed in the two charts. -/
def Agrees (P : Operations V) (C : V →ₗ[ℝ] Matrix n n ℂ)
    (D : W →ₗ[ℝ] Matrix m m ℂ) (f : V → W) (Φ : Choi.Map n m) : Prop :=
  ∀ x ∈ P.states, Φ (C x) = D (f x)

/-- Physical inputs of the reference experiment, including entangled ones. -/
def Passes (R : Operations U) (J : U →ₗ[ℝ] Matrix (n × n) (n × n) ℂ)
    (Φ : Choi.Map n m) : Prop :=
  ∀ z ∈ R.states, (amplify Φ (J z)).PosSemidef

variable [DecidableEq n] [DecidableEq m]

/-- All conclusions use the same extension. In particular the Kraus
minimum and the minimum discarded dimension are the same integer. -/
structure Realizations (Φ : Choi.Map n m) : Prop where
  rank : IsLeast {d : ℕ | ∃ K : Fin d → Matrix m n ℂ,
    Φ = QuantumCode.operation K} (Choi.matrix Φ).rank
  dilation : ∃ A : Matrix (Fin (Choi.matrix Φ).rank × m) n ℂ, Stinespring.Dilates Φ A
  bound : ∀ d : ℕ, ∀ A : Matrix (Fin d × m) n ℂ,
    Stinespring.Dilates Φ A → (Choi.matrix Φ).rank ≤ d
  unique : ∀ d : ℕ, ∀ A B : Matrix (Fin d × m) n ℂ,
    Stinespring.Dilates Φ A → Stinespring.Dilates Φ B →
    ∃ U ∈ unitaryGroup (Fin d) ℂ, U ⊗ₖ (1 : Matrix m m ℂ) * A = B
  unitary : ∀ q : m, ∃ U : Matrix ((n × m) × m) ((n × m) × m) ℂ,
    U ∈ unitaryGroup _ ℂ ∧ ∀ ρ,
    Φ ρ = ptraceA (U * ((ρ ⊗ₖ single q q (1:ℂ)) ⊗ₖ single q q (1:ℂ)) * Uᴴ)
  remote : ∀ (r : Type) (X : Matrix (r × n) (r × n) ℂ), ptraceB (amplify Φ X) = ptraceB X

theorem realizations {Φ : Choi.Map n m} (h : IsChannel Φ) : Realizations Φ := by
  refine ⟨Choi.minimum h.cp,Stinespring.minimal h,?_,fun _ _ _ => Stinespring.unique,
    Stinespring.unitary_realization h,?_⟩
  · intro d A ha
    simpa only [Fintype.card_fin] using Stinespring.dimension ha
  · intro r X
    ext i j
    exact h.tp (X.submatrix (Prod.mk i) (Prod.mk j))

/-- No normalization or positivity condition is needed for uniqueness.
They follow for the unique extension of a preparation process. -/
structure Analysis (P : Operations V) (R : Operations U)
    (C : V →ₗ[ℝ] Matrix n n ℂ) (D : W →ₗ[ℝ] Matrix m m ℂ)
    (J : U →ₗ[ℝ] Matrix (n × n) (n × n) ℂ) (f : V → W) (Φ : Choi.Map n m) : Prop where
  agrees : Agrees P C D f Φ
  unique : ∀ Ψ, Agrees P C D f Ψ → Ψ = Φ
  trace : ∀ X, (Φ X).trace = X.trace
  positive : ∀ X, X.PosSemidef → (Φ X).PosSemidef
  criterion : Passes R J Φ ↔ IsChannel Φ
  choi : Passes R J Φ ↔ (Choi.matrix Φ).PosSemidef
  implementations : Passes R J Φ → Realizations Φ

/-- A deterministic process whose action, when the reference is left
idle, passes every test of positivity on the encoded pair. -/
def Admissible (P : Operations V) (R : Operations U)
    (C : V →ₗ[ℝ] Matrix n n ℂ) (J : U →ₗ[ℝ] Matrix (n × n) (n × n) ℂ)
    (f : V → U) : Prop :=
  Process P R f ∧ ∃ Φ, Agrees P C J f Φ ∧ Passes R J Φ

variable (input : BijOn C P.states (densities n))
    (joint : BijOn J R.states (densities (n × n)))
include input joint

omit input joint [DecidableEq n] in
/-- An arbitrary product labeling has exactly the density matrices of
the labeled size as its range on laboratory preparations. -/
theorem encoded {k : ℕ} {L : U →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ}
    (h : Identifies R L) (e : n ≃ Fin k) :
    ∃ T : U →ₗ[ℝ] Matrix n n ℂ, BijOn T R.states (densities n) ∧
      ∀ x, T x = (L x).submatrix e e := by
  let t := reindexLinearEquiv ℝ ℂ e.symm e.symm
  refine ⟨t.toLinearMap ∘ₗ L,⟨?_,?_,?_⟩,fun _ => rfl⟩
  · intro x hx
    have hy := h.states.mapsTo hx
    exact ⟨hy.1.submatrix e,(trace_relabel e _).trans hy.2⟩
  · exact fun _ hx _ hy eq => h.states.injOn hx hy (t.injective eq)
  · intro X hX
    have y : X.submatrix e.symm e.symm ∈ densities (Fin k) :=
      ⟨hX.1.submatrix e.symm,(trace_relabel e.symm _).trans hX.2⟩
    obtain ⟨z,hz,hz'⟩ := h.states.surjOn y
    refine ⟨z,hz,?_⟩
    change (L z).submatrix e e = X
    simp [hz',submatrix_submatrix]
end FiniteChannels
end
end Theory
