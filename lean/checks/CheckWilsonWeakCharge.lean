import math.WilsonWeakCharge

set_option autoImplicit false
open MeasureTheory Theory Theory.WilsonScreening Theory.WilsonVacuum Theory.WilsonTransfer
open Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonStrongCoupling Theory.WilsonTension
open Theory.SpecialColour

/-! The string tensions of all irreducible representations of SU(n) at weak coupling. The weight is
exp(-β ∑ (1 - Re tr U/n)). The end of the file displays the axioms. -/

namespace Final

/-- **SU(3) on ℤ^(D+3), at every β > 0.** There is an infinite-volume limit P. In every such limit
every irreducible unitary representation has the string tension 0 or that of the quark. -/
theorem two_values (D : ℕ) {β : ℝ} (hb : 0 < β) :
    letI : Extra := ⟨D⟩
    (∃ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU 3), Limit (defining 3) (haar 3) β P) ∧
    ∀ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU 3), Limit (defining 3) (haar 3) β P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU 3) I),
        (∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1) →
          tension S P = 0 ∨ tension S P = tension (defining 3) P := by
  let _ : Extra := ⟨D⟩
  exact ⟨exists_limit _ _ β,fun P h I _ _ _ S irr => special_two_values h hb le_rfl irr⟩

/-- **SU(3) on ℤ⁴ at weak coupling.** For β ≥ 36 the string tension of every irreducible unitary
representation is at most 7·10²¹ (9/β)³, in every infinite-volume limit. -/
theorem weak_three {β : ℝ} (hb : 36 ≤ β) :
    letI : Extra := ⟨1⟩
    ∀ P : Measure ((Fin 4 → ℤ) × Fin 4 → SU 3), Limit (defining 3) (haar 3) β P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU 3) I),
        (∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1) →
          tension S P ≤ 7*10^21 * (9/β)^3 := by
  let _ : Extra := ⟨1⟩
  intro P h I _ _ _ S irr
  have b0 : 0 < β := by linarith
  have e : (((3 : ℕ) : ℝ))^2/β = 9/β := by norm_num
  have a := small_cube h b0 rfl le_rfl (by
    rw [e,← mul_div_assoc,div_le_one b0]
    linarith) irr
  rwa [e] at a

/-- **SU(n) on ℤ³ at weak coupling.** One constant C, which depends only on n, bounds the string
tensions of all irreducible unitary representations by C (n²/β)². For n ≤ 3 this holds in every
limit P. For n ≥ 4 it holds if the translation along the axis 2 is ergodic for P. -/
theorem weak_all (n : ℕ) [NeZero n] : ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 4*(n:ℝ)^2 ≤ β →
    letI : Extra := ⟨0⟩
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P →
      (n ≤ 3 ∨ Ergodic (fun (x : (Fin 3 → ℤ) × Fin 3 → SU n) (e : (Fin 3 → ℤ) × Fin 3) =>
        x (e.1 + Pi.single 2 1,e.2)) P) →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU n) I),
        (∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1) →
          tension S P ≤ C * ((n:ℝ)^2/β)^2 := by
  let _ : Extra := ⟨0⟩
  obtain ⟨C,C0,key⟩ := all_quadratic n
  refine ⟨C,C0,fun {β} hb P h c I _ _ _ S irr => ?_⟩
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have b0 : 0 < β := by nlinarith
  have hp := h.prob
  exact key b0 (by rw [← mul_div_assoc,div_le_one b0]; exact hb) h
    (c.imp_right fun e => clusters_ergodic e) S irr

end Final

#print Irreducible
#check @exists_nality
#check @special_two_values
#check @special_half
#check @small_dim
#check @small_cube
#check @all_dim
#check @all_quadratic

#print axioms Final.two_values
#print axioms Final.weak_three
#print axioms Final.weak_all
#print axioms exists_nality
#print axioms special_two_values
#print axioms special_half
#print axioms small_dim
#print axioms small_cube
#print axioms all_dim
#print axioms all_quadratic
