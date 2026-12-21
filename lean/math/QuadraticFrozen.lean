import math.QuadraticEvolution
import math.GalerkinCore

/-!
# The self-adjoint bilocal field of a continuous distribution

Holding any time slice of the source fixed produces a one-parameter
unitary group. Its generator is exactly the closure of the integrated
Hermitian field on the algebraic word span.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators Galerkin MeasureTheory Filter Topology Set
open scoped InnerProductSpace

variable {H I K E Y : Type} [MetricSpace Y] [NormedAddCommGroup H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : ℂ} {x : I → H} {f : Prep I → K} {g : Prep I → E}
  (F : Density x Y) (s : ℝ)

def Density.freeze : Density x Y where
  legs _ := F.legs s
  amplitude _ := F.amplitude s
  continuous_legs i := (F.continuous_legs i).comp (continuous_const.prodMk continuous_snd)
  continuous_amplitude := F.continuous_amplitude.comp (continuous_const.prodMk continuous_snd)
  bounded := by
    obtain ⟨C,c,b⟩ := F.bounded
    exact ⟨C,c,fun _ => b s⟩

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [InnerProductSpace ℂ H]
  (m : Model t x f) (n : Model t x g) (μ : Measure Y) [IsProbabilityMeasure μ]

theorem Model.fixed_law : CompleteLaw (fun _ => m.integrated F μ s) :=
  m.complete_law (F.freeze s) μ

def Model.continuumField := testHamiltonian (m.integrated F μ s)

def Model.continuumFlow := (m.fixed_law F s μ).group

theorem Model.continuum_generator :
    Stone.generator (m.continuumFlow F s μ) = (m.continuumField F s μ).closure :=
  (m.fixed_law F s μ).hamiltonian.symm

theorem Model.continuum_essential : IsSelfAdjoint (m.continuumField F s μ).closure := by
  rw [← m.continuum_generator]
  exact Stone.self_adjoint _

theorem Model.field_graph (v : core f) :
    (v.val,-Complex.I • m.integrated F μ s v) ∈ (m.continuumField F s μ).graph := by
  rw [Model.continuumField,(m.fixed_law F s μ).operator_graph]
  exact marked _ v

theorem Model.field_conjugates {T : K ≃ₗᵢ[ℂ] E} (e : ∀ q, T (f q) = g q) :
    HamiltonianDictionary.Conjugates (m.continuumField F s μ).closure
      (n.continuumField F s μ).closure T := by
  rw [← m.continuum_generator,← n.continuum_generator]
  exact HamiltonianDictionary.transport fun u =>
    m.distributed_transport n (F.freeze s) μ e 0 u

end
end Theory.QuadraticWords
