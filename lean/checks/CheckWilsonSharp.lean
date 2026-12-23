import math.WilsonSharp

set_option autoImplicit false
open MeasureTheory Real Finset

/-! The final bounds on the string tension at weak coupling, for SU(n) in the defining representation,
with the axioms they use. The definitions behind the statements are displayed in
`CheckWilsonPerimeter`. -/

namespace Final
open Filter Topology Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonStrongCoupling Theory.WilsonTension Theory.SpecialColour

theorem small {n : ℕ} [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    0 < β ∧ 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  refine ⟨b0,?_⟩
  rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
  exact hβ

/-- **SU(n) on ℤ³.** At every β ≥ 4n² there is an infinite-volume limit, and in every such limit the
string tension is at most 5·10¹¹ (n²/β)² log(β/n²). -/
theorem sharp_three (n : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    letI : Extra := ⟨0⟩
    (∃ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P →
      tension (defining n) P ≤ 5*10^11 * ((n:ℝ)^2/β)^2 * log (1/((n:ℝ)^2/β)) := by
  let _ : Extra := ⟨0⟩
  refine ⟨exists_limit (defining n) (haar n) β,fun P h => ?_⟩
  simpa only [Fintype.card_fin] using h.tension_plane rfl (small hβ).1 (small hβ).2

/-- **SU(n) on ℤ⁴.** At every β ≥ 4n² there is an infinite-volume limit, and in every such limit the
string tension is at most 7·10²¹ (n²/β)³. -/
theorem sharp_four (n : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    (∃ P : Measure ((Fin 4 → ℤ) × Fin 4 → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure ((Fin 4 → ℤ) × Fin 4 → SU n), Limit (defining n) (haar n) β P →
      tension (defining n) P ≤ 7*10^21 * ((n:ℝ)^2/β)^3 := by
  refine ⟨exists_limit (defining n) (haar n) β,fun P h => ?_⟩
  let _ : Deep := { D := 1, pos := one_pos }
  simpa only [Fintype.card_fin] using
    Limit.tension_cube (R := defining n) (P := P) rfl h (small hβ).1 (small hβ).2

/-- **SU(n) on ℤ^(D+3) with D ≥ 1.** The string tension is at most a constant times
(n²/β)^(D+2), which is the power d - 1 for the dimension d = D + 3. -/
theorem sharp (D n : ℕ) (hD : 0 < D) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      tension (defining n) P ≤ 10 * (D+2) * ((n:ℝ)^2/β) *
        (125440000 * ((D:ℝ)^2+5*D+5)^2 * ((n:ℝ)^2/β))^(D+1) := by
  let _ : Deep := { D := D, pos := hD }
  intro h
  have k := Limit.tension_dim (R := defining n) (P := P) h (small hβ).1 (small hβ).2
  simp only [Fintype.card_fin] at k
  exact k

/-- The general bound: a box of width w, as long as the loops of the size of the box have a mean
close to one. -/
theorem wide (D n w : ℕ) (hw : 1 ≤ w) [NeZero n] {β : ℝ} (hβ : 0 < β)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      250 * ((D:ℝ)+2) * (w+1) * ((n:ℝ)^2/β) ≤ 1 →
      4 * ((D:ℝ)^2+5*D+5)^2 * (1 - mean (defining n) P (w+1) (w+1)) ≤ 1 →
      tension (defining n) P ≤ 10 * ((D:ℝ)+2) * ((n:ℝ)^2/β) / (w:ℝ)^(D+1) := by
  let _ : Extra := ⟨D⟩
  intro h s g
  have k := h.tension_width hβ hw (by simpa only [Fintype.card_fin] using s) (by
    change Theory.WilsonSharp.ratio * _ ≤ 1
    rw [Theory.WilsonSharp.ratio_eq]
    exact g)
  simp only [Fintype.card_fin] at k
  exact k

end Final

#print axioms Theory.WilsonVacuum.Limit.chain_step
#print axioms Theory.WilsonVacuum.Limit.string_decay
#print axioms Theory.WilsonLoom.Loom.tension_le
#print axioms Theory.WilsonVacuum.Limit.tension_width
#print axioms Theory.WilsonVacuum.Limit.tension_dim
#print axioms Theory.WilsonVacuum.Limit.tension_dim_log
#print axioms Final.sharp_three
#print axioms Final.sharp_four
#print axioms Final.sharp
#print axioms Final.wide
