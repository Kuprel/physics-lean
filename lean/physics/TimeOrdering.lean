import math.TimeOrdering
import physics.SchwingerSpace
import physics.TimeDensity
import physics.TimePackets

/-!
# Euclidean packet vectors in the analytic sector

Time coincidences and the reflection planes are null hyperplanes.
A permutation orders every other contributing configuration. Since
the Euclidean algebra is commutative, the vector then lies in the
analytic sector. This inclusion passes to all joint ordered tests.
-/
namespace Theory.TimeOrdering
open Filter Topology MeasureTheory Set
open SectionDecay (Times Tests)
open TimeLayers (positive vector source layer)
open FieldProducts (Packet)
open SmearFourth (Weak)
open ScalarTransfer (Model)
open FiniteTube (axis)
open TimeSeparable (sector)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} {k : ℕ}

variable (A : Model ht)

theorem permute (s : Times k) (F : Tests k) (σ : Equiv.Perm (Fin k)) :
    layer A (F ∘ σ) (s ∘ σ) = layer A F s := by
  apply SliceLift.equivalent
  have e : (source ht (F ∘ σ) (s ∘ σ)).val = (source ht F s).val := by
    rw [TimeLayers.source_val,TimeLayers.source_val]
    exact Equiv.prod_comp σ (TimeDisintegration.row ht F (TimeLayers.clamp s))
  rw [e]
  exact BulkTransport.Agree.refl _

theorem almost (F : Tests k) : ∀ᵐ s : Times k, vector A F s ∈ sector A := by
  filter_upwards [generic k] with s hs
  by_cases a : s ∈ positive k
  · let σ := Tuple.sort s
    have d := (Tuple.monotone_sort s).strictMono_of_injective (hs.2.comp σ.injective)
    have b : ∀ i, 0 < (s ∘ σ) i := fun i => lt_of_le_of_ne (a _) (hs.1 _).symm
    have e := TimeEuclidean.axis_mem b d
    rw [vector,Set.indicator_of_mem a,← permute A s F σ,← TimePackets.on_axis A _ e]
    exact (TimeSeparable.core A).le_topologicalClosure (Submodule.subset_span
      (mem_iUnion.mpr ⟨k,⟨(⟨_,e⟩,_),rfl⟩⟩))
  rw [vector,Set.indicator_of_notMem a]
  exact (sector A).zero_mem

theorem packet (u : Packet) : FieldProducts.ket A u ∈ sector A := by
  rw [← TimePackets.integral]
  refine TimeDensity.test (TimeSeparable.core A).isClosed_topologicalClosure fun x h => ?_
  rw [← integral_inner (TimeLayers.integrable A u.slab)]
  apply integral_eq_zero_of_ae
  filter_upwards [almost A u.f] with s p
  exact (Submodule.mem_orthogonal' _ _).mp h _ p

open SchwingerVectors (K Rep)

theorem represent {x : K ht} {F : SchwingerGrowth.Points k → ℝ} (p : Rep ht F x) :
    x ∈ sector (SchwingerVectors.A ht) := by
  induction p with
  | word f q => exact packet _ _
  | add _ _ a b => exact Submodule.add_mem _ a b
  | scale r _ a => exact Submodule.smul_mem _ _ a

theorem included (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius) :
    SchwingerSpace.space ht hs ≤ sector (SchwingerVectors.A ht) := by
  refine Submodule.topologicalClosure_minimal _ ?_
    (TimeSeparable.core (SchwingerVectors.A ht)).isClosed_topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k,P⟩,rfl⟩
  obtain ⟨_,_,_,b,l⟩ := SchwingerShift.represents_create ht hs P
  exact (TimeSeparable.core _).isClosed_topologicalClosure.mem_of_tendsto l
    (Eventually.of_forall fun m => represent (b m))

end
end Theory.TimeOrdering
