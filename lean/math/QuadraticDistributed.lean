import math.QuadraticSignal
import math.QuadraticContinuum
import math.QuadraticDictionary

/-!
# A finite-colour dictionary for continuous packet distributions

One unitary matches the free dynamics and all integrated field
rotations. The two sectors have equal vacuum functionals for
compact time profiles on the same space of packet pairs.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies MeasureTheory HamiltonianDictionary CyclicDictionary
open PacketFamily (Act Stationary state flow)
open scoped InnerProductSpace

variable {H I Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : ℕ} {x : I → H} {α : Act I} (d : 0 < D) (h : Stationary α x)
  (μ : Measure Y) [IsProbabilityMeasure μ]

set_option maxHeartbeats 580000 in
theorem distributed_dictionary :
    UnsolvedTargets.duality (state (collective D x) vac) (state (boundary D x) vac)
      (action (flow (stationary_collective D h))) (action (flow (stationary_boundary D h)))
      ((leftModel d x).observeField μ) ((rightModel d x).observeField μ)
      ((leftModel d x).continuumResponse h μ) ((rightModel d x).continuumResponse h μ) := by
  have e := (SingletFamilies.unitary D h).choose_spec.1
  exact ⟨_,e vac,PacketFamily.time (stationary_collective D h)
    (stationary_boundary D h) e,(leftModel d x).transportField (rightModel d x) μ e,
    fun J => (leftModel d x).same_signal (rightModel d x) h μ J e⟩

theorem unique_distributed (x : I → H) :
    ∃! T, Dictionary ((leftModel d x).observeField μ) ((rightModel d x).observeField μ)
      (state (collective D x) vac) (state (boundary D x) vac) T := by
  have e := (PacketFamily.unitary (matching D x)).choose_spec
  have v : Dictionary ((leftModel d x).observeField μ) ((rightModel d x).observeField μ)
      (state (collective D x) vac) (state (boundary D x) vac) _ :=
    ⟨e vac,(leftModel d x).transportField (rightModel d x) μ e⟩
  exact ⟨_,v,fun _ b => CyclicDictionary.unique ((leftModel d x).cyclicField μ) b v⟩

set_option maxHeartbeats 660000 in
theorem full_transport :
    ∃ T : PacketFamily.space (collective D x) ≃ₗᵢ[ℂ] PacketFamily.space (boundary D x),
      (∀ p, T (state (collective D x) p) = state (boundary D x) p) ∧
      Conjugates (Stone.generator (flow (stationary_collective D h)))
        (Stone.generator (flow (stationary_boundary D h))) T ∧
      (∀ F : Density x Y, ∀ s, Conjugates
        ((leftModel d x).continuumField F s μ).closure
        ((rightModel d x).continuumField F s μ).closure T) ∧
      (∀ F : Density x Y, ∀ s u w,
        T ((leftModel d x).distributed F μ s u w) =
          (rightModel d x).distributed F μ s u (T w)) ∧
      (∀ J : Profile x Y, ∀ w, T ((leftModel d x).continuumScatter h μ J w) =
        (rightModel d x).continuumScatter h μ J (T w)) := by
  have e := (SingletFamilies.unitary D h).choose_spec.1
  exact ⟨_,e,(SingletFamilies.unitary D h).choose_spec.2.1,
    fun F s => (leftModel d x).field_conjugates F s (rightModel d x) μ e,
    fun F => (leftModel d x).distributed_transport (rightModel d x) F μ e,
    fun J => (leftModel d x).scattering_transform (rightModel d x) h μ J e⟩

end
end Theory.QuadraticWords
