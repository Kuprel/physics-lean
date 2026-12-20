import math.TimeEdge
import math.FockMotion

/-!
# Positive diagonal spectra give the time boundary condition

A Hilbert space can sit isometrically inside a larger occupation
space. Only its individual coefficients that occur in the image
must have nonnegative energy.
-/
namespace Theory.TimeEdge
noncomputable section
set_option autoImplicit false
open SpectralPrimitive MeasureTheory DiagonalEnergy
open QuantumField (phase)
open scoped InnerProductSpace

variable {J H : Type*} [Countable J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : Stone.Flow H}

theorem of_diagonal (E : J → ℝ) (U : H →ₗᵢ[ℂ] Space J)
    (h : ∀ t x, U (F.U t x) = FockMotion.flow E t (U x))
    (hp : ∀ (x : H) (j : J), U x j ≠ 0 → 0 ≤ E j) : Admissible F := by
  classical
  intro P v
  let u := (InnerProductSpace.toDual ℂ H).symm P
  let a (j : J) := ⟪U u j,U v j⟫_ℂ
  let E' (j : J) := max 0 (E j)
  let : MeasurableSpace J := ⊤
  let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have hi : Integrable a Measure.count :=
    integrable_count_iff.mpr (lp.summable_inner (U u) (U v) (𝕜 := ℂ)).norm
  apply of_integral hi (measurable_of_countable E') (ae_of_all _ fun j => le_max_left _ _)
  intro t
  have eq (j : J) : a j * wave (E' j) t = ⟪U u j,U (F.U (-t) v) j⟫_ℂ := by
    rw [h, FockMotion.flow_apply]
    by_cases hz : U v j = 0
    · simp [a,hz]
    have hj : E' j = E j := max_eq_right (hp v j hz)
    simp only [a, wave, hj, phase, RCLike.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    ring_nf
  have it : Integrable (fun j => ⟪U u j,U (F.U (-t) v) j⟫_ℂ) Measure.count :=
    integrable_count_iff.mpr (lp.summable_inner _ _ (𝕜 := ℂ)).norm
  simp only [value,eq,integral_countable it, Measure.real, Measure.count_singleton,
    ENNReal.toReal_one, one_smul, ← lp.inner_eq_tsum, U.inner_map_map]
  exact InnerProductSpace.toDual_symm_apply

end
end Theory.TimeEdge
