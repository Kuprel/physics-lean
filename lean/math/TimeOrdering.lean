import math.TimeLayers
import math.TimeDensity
import math.SchwingerSpace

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
open TimeLayers (positive)
open FieldProducts (Packet)

open FiniteTube (axis)

open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {k : ℕ}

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

end
end Theory.TimeOrdering
