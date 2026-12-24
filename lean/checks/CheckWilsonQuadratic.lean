import math.WilsonQuadratic
import math.UnitaryGenerators

set_option autoImplicit false
open MeasureTheory Real

/-! In dimension 3 the string tension is at most a constant times (n²/β)², for SU(n) and U(n) in the
defining representation. The end of the file displays the axioms of the theorem and of its main
steps. The definitions behind the statements are displayed in `CheckWilsonPerimeter`. -/

namespace Final
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonStrongCoupling Theory.WilsonTension Theory.SpecialColour Theory.UnitaryGenerators

theorem weak {n : ℕ} [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    0 < β ∧ 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  refine ⟨b0,?_⟩
  rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
  exact hβ

/-- **SU(n) on ℤ³.** There is a constant C which depends only on n. At every β ≥ 4n² there is an
infinite-volume limit, and the string tension of every such limit is at most C (n²/β)². -/
theorem quadratic_special (n : ℕ) [NeZero n] : ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 4*(n:ℝ)^2 ≤ β →
    letI : Extra := ⟨0⟩
    (∃ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P →
      0 ≤ tension (defining n) P ∧ tension (defining n) P ≤ C * ((n:ℝ)^2/β)^2 := by
  let _ : Extra := ⟨0⟩
  obtain ⟨C,C0,key⟩ := Limit.tension_quadratic (Fin n)
  refine ⟨C,C0,fun {β} hβ => ⟨exists_limit (defining n) (haar n) β,fun P h => ?_⟩⟩
  obtain ⟨b0,small⟩ := weak hβ
  exact ⟨tension_nonneg h b0.le,by simpa only [Fintype.card_fin] using key h b0 small⟩

/-- **U(n) on ℤ³.** -/
theorem quadratic_unitary (n : ℕ) [NeZero n] : ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 4*(n:ℝ)^2 ≤ β →
    letI : Extra := ⟨0⟩
    (∃ P : Measure ((Fin 3 → ℤ) × Fin 3 → UN n), Limit (unitaryColour n) (unitaryHaar n) β P) ∧
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → UN n), Limit (unitaryColour n) (unitaryHaar n) β P →
      0 ≤ tension (unitaryColour n) P ∧ tension (unitaryColour n) P ≤ C * ((n:ℝ)^2/β)^2 := by
  let _ : Extra := ⟨0⟩
  obtain ⟨C,C0,key⟩ := Limit.tension_quadratic (Fin n)
  refine ⟨C,C0,fun {β} hβ => ⟨exists_limit (unitaryColour n) (unitaryHaar n) β,fun P h => ?_⟩⟩
  obtain ⟨b0,small⟩ := weak hβ
  exact ⟨tension_nonneg h b0.le,by simpa only [Fintype.card_fin] using key h b0 small⟩

end Final

/-! ## The axioms -/

#print axioms Final.quadratic_special
#print axioms Final.quadratic_unitary
#print axioms Theory.WilsonVacuum.Limit.tension_quadratic
#print axioms Theory.WilsonVacuum.Limit.levels
#print axioms Theory.WilsonVacuum.Limit.slip
#print axioms Theory.WilsonNoise.noise_size
#print axioms Theory.WilsonVacuum.Limit.one_step
#print axioms Theory.WilsonVacuum.Limit.cord_climb
#print axioms Theory.WilsonVacuum.Limit.slack_climb
#print axioms Theory.WilsonVacuum.Limit.slack_mean
#print axioms Theory.WilsonVacuum.Limit.twist_step
#print axioms Theory.WilsonVacuum.Limit.fold_chain
#print axioms Theory.WilsonVacuum.Limit.beak_small
#print axioms Theory.WilsonVacuum.Limit.fat_string
#print axioms Theory.WilsonVacuum.Limit.thick_decay
#print axioms Theory.WilsonVacuum.Limit.odd_sum
