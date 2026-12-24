import math.WilsonUniform
import math.UnitaryGenerators

set_option autoImplicit false
open MeasureTheory Real

/-! The string tension is at most C (n²/β)² for β ≥ 4n², with one constant C for all n and all gauge groups. The constant
depends only on the dimension d = D + 3. In the statements it is chosen before the group and before n. The end of the file
displays the axioms of the theorem and of its main steps. The definitions behind the statements are displayed in
`CheckWilsonPerimeter`. -/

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

/-- **All compact gauge groups on ℤ^(D+3).** There is a constant C which depends only on D. Let R be a continuous unitary
representation of dimension n of a compact group G. At every β ≥ 4n² there is an infinite-volume limit, and the string
tension of every such limit is at most C (n²/β)². -/
theorem uniform (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (n : ℕ) [NeZero n] (R : Colour G (Fin n)) {β : ℝ}, 4*(n:ℝ)^2 ≤ β →
    letI : Extra := ⟨D⟩
    (∃ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → G), Limit R ν β P) ∧
    ∀ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → G), Limit R ν β P →
      0 ≤ tension R P ∧ tension R P ≤ C * ((n:ℝ)^2/β)^2 := by
  let _ : Extra := ⟨D⟩
  obtain ⟨C,C0,key⟩ := Limit.tension_uniform
  refine ⟨C,C0,fun {G} _ _ _ _ _ _ _ _ ν _ _ n _ R {β} hβ => ⟨exists_limit R ν β,fun P h => ?_⟩⟩
  obtain ⟨b0,small⟩ := weak hβ
  exact ⟨tension_nonneg h b0.le,by simpa only [Fintype.card_fin] using key h b0 small⟩

/-- **SU(n) on ℤ³ for all n at once.** -/
theorem uniform_special : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] {β : ℝ}, 4*(n:ℝ)^2 ≤ β →
    letI : Extra := ⟨0⟩
    (∃ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P →
      0 ≤ tension (defining n) P ∧ tension (defining n) P ≤ C * ((n:ℝ)^2/β)^2 := by
  obtain ⟨C,C0,key⟩ := uniform 0
  exact ⟨C,C0,fun n _ {β} hβ => key (haar n) n (defining n) hβ⟩

/-- **U(n) on ℤ³ for all n at once.** -/
theorem uniform_unitary : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] {β : ℝ}, 4*(n:ℝ)^2 ≤ β →
    letI : Extra := ⟨0⟩
    (∃ P : Measure ((Fin 3 → ℤ) × Fin 3 → UN n), Limit (unitaryColour n) (unitaryHaar n) β P) ∧
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → UN n), Limit (unitaryColour n) (unitaryHaar n) β P →
      0 ≤ tension (unitaryColour n) P ∧ tension (unitaryColour n) P ≤ C * ((n:ℝ)^2/β)^2 := by
  obtain ⟨C,C0,key⟩ := uniform 0
  exact ⟨C,C0,fun n _ {β} hβ => key (unitaryHaar n) n (unitaryColour n) hβ⟩

/-- **SU(n) on ℤ³ at a fixed 't Hooft coupling l = n²/β.** The bound C l² is the same for all n. In particular it also holds
for every limit of the string tensions when n tends to infinity. -/
theorem uniform_coupling : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ}, 0 < l → l ≤ 1/4 → ∀ (n : ℕ) [NeZero n],
    letI : Extra := ⟨0⟩
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) ((n:ℝ)^2/l) P →
      tension (defining n) P ≤ C * l^2 := by
  obtain ⟨C,C0,key⟩ := uniform_special
  refine ⟨C,C0,fun {l} l0 l1 n _ P h => ?_⟩
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have big : 4*(n:ℝ)^2 ≤ (n:ℝ)^2/l := by
    rw [le_div_iff₀ l0]
    nlinarith only [mul_le_mul_of_nonneg_left l1 (sq_nonneg (n:ℝ))]
  have e : (n:ℝ)^2/((n:ℝ)^2/l) = l := by field_simp
  simpa only [e] using ((key n big).2 P h).2

end Final

/-! ## The statement and the axioms -/

set_option pp.explicit false in
#check @Theory.WilsonVacuum.Limit.tension_uniform

#print axioms Final.uniform
#print axioms Final.uniform_special
#print axioms Final.uniform_unitary
#print axioms Final.uniform_coupling
#print axioms Theory.WilsonVacuum.Limit.tension_uniform
#print axioms Theory.WilsonVacuum.Limit.levels_fine
#print axioms Theory.WilsonVacuum.Limit.slip_fine
#print axioms Theory.WilsonNoiseLevel.noise_fine
#print axioms Theory.WilsonVacuum.Limit.one_step
#print axioms Theory.WilsonVacuum.Limit.total_fine
#print axioms Theory.WilsonVacuum.Limit.fold_fine
#print axioms Theory.WilsonVacuum.Limit.drag_fine
#print axioms Theory.WilsonVacuum.Limit.slack_fine
#print axioms Theory.WilsonVacuum.Limit.mean_fine
#print axioms Theory.WilsonVacuum.Limit.chain_fine
#print axioms Theory.WilsonVacuum.Limit.beak_fine
#print axioms Theory.WilsonVacuum.Limit.twist_fine
#print axioms Theory.WilsonVacuum.Limit.fat_string
