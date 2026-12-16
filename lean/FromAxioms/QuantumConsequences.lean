import FromAxioms.SourceReconstruction

/-!
# Using the reconstructed coordinates

These consequences let arguments in matrix coordinates start with the
physical preparations, tests and changes. They make no assumption about
the state left by a measuring device.
-/
namespace FromAxioms.QuantumConsequences
open Matrix StateCount QubitFromModel QuantumTheory ModelOperations StateAutomorphisms
open ThreeDimensions Turns TwoBits PairFromModel OperationalRegisters
open KadisonWigner StateEffects Universal
open scoped ComplexOrder
noncomputable section

variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {M : Model ρ S F H} {O : Family F} {N : ℕ}

/-- The operational pair and laboratory rules suffice for each corollary. -/
structure Rules (M : Model ρ S F H) (O : Family F) : Prop where
  subspace : TestExtension.Subspaces O
  base : ∀ n, 1 ≤ n → ∃ w : Apart.Weight (F n), (O n).states = Apart.base w
  idle : SourceNode.A13 M.tables O
  extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
    SwapCnot.Extends (M.states K) (linearMaps (M.changes K))
  paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
    QuantumLinks.PairPaths (M.states K) (M.changes K)
  wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → MeasurementMixtures.Wiring M O K

variable (h : Rules M O) (hn : 1 ≤ N)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
include h hn

theorem coordinates : Reconstructed O N :=
  (TestExtension.reconstruct O M h.subspace h.base h.extend h.paths h.wire h.idle).2 N hn

/-- All matrix preparations can be used, with the predicted statistics
of every effect in one common chart. -/
theorem preparations_and_tests :
    ∃ C : (F N).Space →ₗ[ℝ] A, Identifies (O N) C ∧
      ∀ E : A, Effect E → ∃ f ∈ (O N).effects, ∀ X ∈ densities (Fin N),
        ∃ x ∈ (O N).states, C x = X ∧ f x = (X * E).trace.re := by
  obtain ⟨C,hc⟩ := coordinates h hn
  refine ⟨C,hc,fun E he => ?_⟩
  obtain ⟨f,hf,he'⟩ := hc.test _ he
  refine ⟨f,hf, fun X hx => ?_⟩
  obtain ⟨x,ha,hx'⟩ := hc.states.surjOn hx
  exact ⟨x,ha,hx',by rw [he' x ha,hx',trace_mul_comm]; rfl⟩

/-- The yes probability of a projection is the weight of its projected block. -/
theorem projection_reading {P : A} (hp : P.IsHermitian) (hsq : P * P = P) :
    ∃ C : (F N).Space →ₗ[ℝ] A, Identifies (O N) C ∧
      ∃ f ∈ (O N).effects, ∀ x ∈ (O N).states, f x = (P * C x * P).trace.re := by
  obtain ⟨C,hc⟩ := coordinates h hn
  have he : Effect P := by
    constructor
    · simpa only [hp.eq,hsq] using posSemidef_conjTranspose_mul_self P
    · have hz : (1 - P)ᴴ * (1 - P) = 1 - P := by
        rw [conjTranspose_sub,conjTranspose_one,hp.eq,sub_mul,one_mul,mul_sub,
          mul_one,hsq,sub_self,sub_zero]
      exact hz ▸ posSemidef_conjTranspose_mul_self (1 - P)
  obtain ⟨f,hf,he'⟩ := hc.test _ he
  exact ⟨C,hc,f,hf,fun x hx => by rw [he' _ hx,trace_mul_cycle,hsq]; rfl⟩

/-- A reversible action on preparations induces a unitary action on
the corresponding rays. Phases remain unconstrained. -/
theorem action_on_rays :
    ∃ C : (F N).Space →ₗ[ℝ] A, Identifies (O N) C ∧
      ∀ g ∈ (O N).changes, ∃ U : A, Uᴴ * U = 1 ∧
        ∀ (v : Fin N → ℂ) (x), x ∈ (O N).states → C x = ketbra v v →
          C (g x) = ketbra (U *ᵥ v) (U *ᵥ v) := by
  obtain ⟨C,hc⟩ := coordinates h hn
  refine ⟨C,hc,fun g hg => ?_⟩
  obtain ⟨U,hu,he⟩ := hc.change g hg
  exact ⟨U,hu,fun v x hx hv => by rw [he _ hx,hv,conjN_ketbra]⟩

/-- Two gates in succession implement the product matrix on every state. -/
theorem compose_gates {U V : A} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∃ C : (F N).Space →ₗ[ℝ] A, Identifies (O N) C ∧
      ∃ f ∈ (O N).changes, ∃ g ∈ (O N).changes, ∀ x ∈ (O N).states,
        C (f (g x)) = conjN (U * V) (C x) := by
  obtain ⟨C,hc⟩ := coordinates h hn
  obtain ⟨f,hf,hf'⟩ := hc.gate U hu
  obtain ⟨g,hg,hg'⟩ := hc.gate V hv
  exact ⟨C,hc,f,hf,g,hg,fun x hx => by
    rw [hf' _ (moves _ hg hx),hg' x hx,conjN_mul]⟩

end
end FromAxioms.QuantumConsequences
