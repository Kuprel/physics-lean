import math.WilsonPowerTension

set_option autoImplicit false
open MeasureTheory Theory Theory.WilsonScreening Theory.WilsonVacuum Theory.WilsonTransfer
open Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonStrongCoupling Theory.WilsonTension
open Theory.SpecialColour

/-! The string tensions of all charges at weak coupling in every infinite-volume limit, without an
assumption about the limit. The weight is exp(-β ∑ (1 - Re tr U/n)). The end of the file displays the
definitions and the axioms. -/

namespace Final

/-- **SU(n) on ℤ⁴.** At every β ≥ n⁴ there is an infinite-volume limit, and in every such limit the
string tension of every irreducible unitary representation is at most 1.1·10²⁰ (n⁴/β)³. -/
theorem every_four (n : ℕ) [NeZero n] {β : ℝ} (hβ : (n:ℝ)^4 ≤ β) :
    letI : Extra := ⟨1⟩
    (∃ P : Measure ((Fin 4 → ℤ) × Fin 4 → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure ((Fin 4 → ℤ) × Fin 4 → SU n), Limit (defining n) (haar n) β P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU n) I),
        (∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1) →
          tension S P ≤ 11*10^19 * ((n:ℝ)^4/β)^3 := by
  let _ : Deep := { D := 1, pos := one_pos }
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have b0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  exact ⟨exists_limit (defining n) (haar n) β,fun P h I _ _ _ S irr =>
    WilsonCopies.every_cube rfl h b0 hβ irr⟩

/-- **SU(n) on ℤ³.** At every β ≥ n⁴ the string tension of every irreducible unitary representation is
at most 5·10¹¹ q² log(1/q) with q = n⁴/(4β), in every infinite-volume limit. -/
theorem every_three (n : ℕ) [NeZero n] {β : ℝ} (hβ : (n:ℝ)^4 ≤ β) :
    letI : Extra := ⟨0⟩
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU n) I),
        (∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1) →
          tension S P ≤ 5*10^11 * ((n:ℝ)^4/(4*β))^2 * Real.log (1/((n:ℝ)^4/(4*β))) := by
  let _ : Extra := ⟨0⟩
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have b0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  exact fun P h I _ _ _ S irr => WilsonCopies.every_plane rfl h b0 hβ irr

/-- **SU(n) on ℤ^(D+3) with D ≥ 1.** For all irreducible representations together the string tension
is at most a constant times (n⁴/β)^(D+2), which is the power d - 1 for the dimension d = D + 3. -/
theorem every (D n : ℕ) (hD : 0 < D) [NeZero n] {β : ℝ} (hβ : (n:ℝ)^4 ≤ β) :
    letI : Extra := ⟨D⟩
    ∀ P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n), Limit (defining n) (haar n) β P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU n) I),
        (∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1) →
          tension S P ≤ 10 * (D+2) * ((n:ℝ)^4/(4*β)) *
            (125440000 * ((D:ℝ)^2+5*D+5)^2 * ((n:ℝ)^4/(4*β)))^(D+1) := by
  let _ : Deep := { D := D, pos := hD }
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have b0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  exact fun P h I _ _ _ S irr => WilsonCopies.every_dim h b0 hβ irr

/-- **SU(n) on ℤ³.** Let S be a representation in which the central element exp(2πi/n) acts as
exp(2πi/n)^k, and let m = min(k,n-k). If 4 m² n² ≤ β, then the string tension of S is at most
5·10¹¹ (m²n²/β)² log(β/(m²n²)) in every infinite-volume limit. -/
theorem charge_three (n k m : ℕ) [NeZero n] (hk : k ≤ n) (hm : m = min k (n-k)) {β : ℝ}
    (hb : 0 < β) (hβ : 4*((m:ℝ)^2*(n:ℝ)^2) ≤ β) :
    letI : Extra := ⟨0⟩
    ∀ P : Measure ((Fin 3 → ℤ) × Fin 3 → SU n), Limit (defining n) (haar n) β P →
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (S : Colour (SU n) I),
        S.ρ (centre n) = Complex.exp (2*Real.pi*Complex.I/n)^k • 1 →
          tension S P ≤ 5*10^11 * ((m:ℝ)^2*(n:ℝ)^2/β)^2 * Real.log (1/((m:ℝ)^2*(n:ℝ)^2/β)) := by
  let _ : Extra := ⟨0⟩
  intro P h I _ _ _ S a
  have e : (m:ℝ)^2 * ((n:ℝ)^2/β) = (m:ℝ)^2*(n:ℝ)^2/β := by ring
  have k := WilsonCopies.special_plane rfl h hb hk a (by
    rw [← hm,e,← mul_div_assoc]
    exact (div_le_one hb).mpr hβ)
  rw [← hm,e] at k
  exact k

/-- **Any compact gauge group on ℤ^(D+3) with D ≥ 1.** Let ρ be the faithful unitary representation in
the action, of dimension N. Let S be a representation in which the centre acts by the m-th powers of
the scalars by which it acts in ρ. If 4 m² N² ≤ β, then the string tension of S is at most a
constant times (m²N²/β)^(D+2). -/
theorem charge (D m : ℕ) (hD : 0 < D) {G N I : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I]
    [DecidableEq I] [Nonempty I] (R : Colour G N) (S : Colour G I) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (hb : 0 < β)
    (hβ : 4*((m:ℝ)^2*(Fintype.card N : ℝ)^2) ≤ β) (inj : Function.Injective R.ρ)
    (pow : ∀ z ∈ Subgroup.center G, ∃ a : ℂ, R.ρ z = a • 1 ∧ S.ρ z = a^m • 1)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → G)) :
    letI : Extra := ⟨D⟩
    Limit R ν β P →
      tension S P ≤ 10 * (D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
        (125440000 * ((D:ℝ)^2+5*D+5)^2 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)))^(D+1) := by
  let _ : Deep := { D := D, pos := hD }
  intro h
  refine h.power_dim hb inj pow ?_
  have e : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) =
      4*((m:ℝ)^2*(Fintype.card N : ℝ)^2)/β := by ring
  rw [e]
  exact (div_le_one hb).mpr hβ

end Final

#print Theory.WilsonTension.mean
#print Theory.WilsonTension.rate
#print Theory.WilsonTension.tension
#print Theory.WilsonCopies.Slot
#print Theory.WilsonCopies.Cabled
#check @Limit.copy_step
#check @WilsonCopies.middle_slots
#check @WilsonCopies.Loom.cable_le
#check @Limit.cable_width
#check @Limit.power_dim_log

#print axioms Final.every_four
#print axioms Final.every_three
#print axioms Final.every
#print axioms Final.charge_three
#print axioms Final.charge
#print axioms Limit.copy_step
#print axioms WilsonCopies.middle_slots
#print axioms Limit.cable_width
#print axioms Limit.power_dim_log
