import math.WilsonPerimeter

set_option autoImplicit false
open MeasureTheory Real Finset

/-! The definitions behind the bounds on the string tension of the order l² in all dimensions, tests
of the hypotheses of the two inductions, and the final theorems for SU(n). -/

/-- The hypotheses of the induction for d ≥ 3 can be met. -/
example : Theory.WilsonScaleLog.Planar (1/4) fun _ _ => 0 where
  pos := by norm_num
  left _ := monotone_const
  right _ := monotone_const
  linear _ _ := by simp
  one _ _ := by positivity
  split _ _ _ _ _ _ := by
    simp only [Theory.WilsonScaleLog.tips,sqrt_zero,sum_const_zero,mul_zero,add_zero]
    positivity

/-- The hypotheses of the induction for d ≥ 4 can be met. -/
example : Theory.WilsonScaleSum.Spread (1/4) fun _ _ => 0 where
  pos := by norm_num
  left _ := monotone_const
  right _ := monotone_const
  linear _ _ := by simp
  one _ _ := by positivity
  split _ _ _ _ _ _ _ := by
    simp only [sqrt_zero,sum_const_zero,mul_zero,add_zero,zero_add]
    positivity

namespace Final
open Filter Topology Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonStrongCoupling Theory.WilsonTension Theory.SpecialColour

/-- The dimension is D + 3. Without the parameter it is four. -/
example (D : ℕ) : Fintype.card (@Axis ⟨D⟩) = D + 3 := Fintype.card_fin _

example : Fintype.card Axis = 4 := rfl

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G] (R : Colour G N) (P : Measure (Cell → G))

/-- A configuration has one group element for each pair of a site and a direction. -/
example : Cell = ((Axis → ℤ) × Axis) := rfl

/-- The mean of a loop is the mean of the normalized real trace of the product of its links. -/
example (r T : ℕ) : mean R P r T = ∫ x, (R.ρ (path 0 0 T x * path 1 (0 + T • unit 0) r x *
    (path 0 (0 + r • unit 1) T x)⁻¹ * (path 1 0 r x)⁻¹)).trace.re / Fintype.card N ∂P := rfl

example : tension R P = ⨅ p : ℕ × ℕ,
    -log (mean R P (p.1+1) (p.2+1)) / (((p.1+1 : ℕ):ℝ) * ((p.2+1 : ℕ):ℝ)) := rfl

/-- An infinite-volume limit: a limit point of the means over the periodic lattices. -/
example [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) :
    Limit R ν β P ↔ IsProbabilityMeasure P ∧ ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      ∀ f : C(Cell → G,ℝ), Tendsto (fun n : ℕ => ∫ x, f x ∂torus R ν β (2*n+1)) l
        (𝓝 (∫ x, f x ∂P)) := ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

end

/-- **SU(n) in the defining representation, in dimension D + 3.** At every β ≥ 4n² there is an
infinite-volume limit. In every such limit the rates of large loops converge to the string tension,
which is at most 10¹⁶ (n²/β)² log(β/n²)². -/
theorem special (D n : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    letI : Extra := ⟨D⟩
    (∃ P : Measure (Cell → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure (Cell → SU n), Limit (defining n) (haar n) β P →
      Tendsto (fun p : ℕ × ℕ => -log (mean (defining n) P p.1 p.2) / (p.1*p.2))
        (atTop ×ˢ atTop) (𝓝 (tension (defining n) P)) ∧
      0 ≤ tension (defining n) P ∧
      tension (defining n) P ≤ 10^16 * ((n:ℝ)^2/β)^2 * log (1/((n:ℝ)^2/β))^2 := by
  let _ : Extra := ⟨D⟩
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
    rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
    exact hβ
  refine ⟨exists_limit (defining n) (haar n) β,fun P h => ⟨h.rate_tendsto b0 small,
    tension_nonneg h b0.le,?_⟩⟩
  simpa only [Fintype.card_fin] using h.tension_log b0 small

/-- **In dimension D + 3 ≥ 4 the string tension is at most 10¹⁴ (n²/β)².** -/
theorem special_deep (D n : ℕ) (hD : 0 < D) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    letI : Extra := ⟨D⟩
    ∀ P : Measure (Cell → SU n), Limit (defining n) (haar n) β P →
      tension (defining n) P ≤ 10^14 * ((n:ℝ)^2/β)^2 := by
  let _ : Deep := { D := D, pos := hD }
  intro P h
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
    rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
    exact hβ
  simpa only [Fintype.card_fin] using h.tension_sq b0 small

/-- The statement on ℤ⁴, in the notation of the other files. -/
theorem special_four (n : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) (P : Measure (Cell → SU n))
    (h : Limit (defining n) (haar n) β P) : tension (defining n) P ≤ 10^14 * ((n:ℝ)^2/β)^2 :=
  special_deep 1 n one_pos hβ P h

/-- The two theorems with the lattice ℤ^(D+3) written out: the dimension is not the default four. -/
example (D n : ℕ) (hD : 0 < D) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β)
    (P : Measure ((Fin (D+3) → ℤ) × Fin (D+3) → SU n)) :
    letI : Extra := ⟨D⟩
    Limit (defining n) (haar n) β P →
      tension (defining n) P ≤ 10^16 * ((n:ℝ)^2/β)^2 * log (1/((n:ℝ)^2/β))^2 ∧
      tension (defining n) P ≤ 10^14 * ((n:ℝ)^2/β)^2 := fun h =>
  ⟨((special D n hβ).2 P h).2.2,special_deep D n hD hβ P h⟩

end Final

#print axioms Theory.WilsonVacuum.Limit.planar
#print axioms Theory.WilsonVacuum.Limit.loop_log
#print axioms Theory.WilsonVacuum.Limit.tension_log
#print axioms Theory.WilsonVacuum.Limit.spread
#print axioms Theory.WilsonVacuum.Limit.loop_le
#print axioms Theory.WilsonVacuum.Limit.tension_sq
#print axioms Theory.WilsonVacuum.Limit.rate_tendsto
#print axioms Final.special
#print axioms Final.special_deep
#print axioms Final.special_four
