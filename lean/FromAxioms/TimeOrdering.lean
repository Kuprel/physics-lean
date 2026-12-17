import FromAxioms.TimePackets
import FromAxioms.TimeDensity
import FromAxioms.SchwingerSpace

/-!
# Euclidean packet vectors in the analytic sector

Time coincidences and the reflection planes are null hyperplanes.
A permutation orders every other contributing configuration. Since
the Euclidean algebra is commutative, the vector then lies in the
analytic sector. This inclusion passes to all joint ordered tests.
-/
namespace FromAxioms.TimeOrdering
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

theorem hyperplane (L : Times k →ₗ[ℝ] ℝ) (p : ∃ x, L x ≠ 0) :
    ∀ᵐ x, L x ≠ 0 := by
  have h : LinearMap.ker L ≠ ⊤ := by
    obtain ⟨x,b⟩ := p
    intro e
    exact b (show x ∈ LinearMap.ker L by rw [e]; trivial)
  apply ae_iff.mpr
  refine measure_mono_null (t := (LinearMap.ker L : Set (Times k))) ?_
    (Measure.addHaar_submodule volume _ h)
  exact fun _ a => not_not.mp a

theorem generic (k : ℕ) :
    ∀ᵐ x : Times k, (∀ i, x i ≠ 0) ∧ Function.Injective x := by
  have h (i j : Fin k) : ∀ᵐ x : Times k, x i = x j → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    let L : Times k →ₗ[ℝ] ℝ :=
      (LinearMap.proj i : Times k →ₗ[ℝ] ℝ) - (LinearMap.proj j : Times k →ₗ[ℝ] ℝ)
    have a : ∃ x, L x ≠ 0 := ⟨Pi.single i 1,by simp [L,Ne.symm e]⟩
    filter_upwards [hyperplane L a] with x b
    exact fun q => False.elim (b (sub_eq_zero.mpr q))
  have u (i : Fin k) : ∀ᵐ x : Times k, x i ≠ 0 :=
    hyperplane (LinearMap.proj i : Times k →ₗ[ℝ] ℝ) ⟨fun _ => 1,one_ne_zero⟩
  filter_upwards [ae_all_iff.mpr u,ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx d
  exact ⟨hx,fun i j => d i j⟩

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
end FromAxioms.TimeOrdering
