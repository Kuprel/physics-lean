import math.WilsonFineLine
import math.WilsonBeak
/-!
# Paths which become fatter with the distance, in the normalised norms

The path `beak` from X to X + B^j e_c uses at the distance B^i from X lines of level i. It is close to the line of level j if
the plaquettes of the lines of all lower levels are small (`Limit.beak_fine`). The constant depends only on m and on the
dimension. `crease` is the sum of the plaquettes near the origin.
-/

set_option autoImplicit false

namespace Theory.WilsonBeakLevel
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonBeak
open Theory.WilsonSize Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel Theory.WilsonFineLine
open scoped Matrix BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

/-- The sum of the plaquettes over a brick, in the norm of level q. -/
def crease (q : ℕ) (A : Finset Axis) (m : ℕ) (x : Cell → Uni N) : ℝ :=
  ∑ w ∈ brick A (3*m+1), ∑ c ∈ A, ∑ c' ∈ A, curl q x w c c'

theorem crease_nonneg (q : ℕ) (A : Finset Axis) (m : ℕ) (x : Cell → Uni N) : 0 ≤ crease q A m x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => curl_nonneg _ _ _ _ _

theorem crease_calm (q : ℕ) (A : Finset Axis) (m : ℕ) (x : Cell → Uni N) :
    WilsonBendLevel.Calm q x A (3*m+1) (crease q A m x) := fun w hw c hc c' hc' => by
  have a := single_le_sum (f := fun c' => curl q x w c c') (fun _ _ => curl_nonneg _ _ _ _ _) hc'
  have b := single_le_sum (f := fun c => ∑ c' ∈ A, curl q x w c c')
    (fun _ _ => sum_nonneg fun _ _ => curl_nonneg _ _ _ _ _) hc
  have d := single_le_sum (f := fun w => ∑ c ∈ A, ∑ c' ∈ A, curl q x w c c')
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => curl_nonneg _ _ _ _ _) hw
  exact a.trans (b.trans d)

/-- One level more. The line of level j+1 is close to the straight chain of lines of level j. -/
theorem beak_step (q : ℕ) {A : Finset Axis} {c : Axis} (hc : c ∈ A) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) :
    level q ((beak A m c (j+1) y X : Matrix N N ℂ) - (cord A m (j+1) y X c : Matrix N N ℂ)) ≤
      level q ((beak A m c j y X : Matrix N N ℂ) - (cord A m j y X c : Matrix N N ℂ)) +
        (2*m+1) * (Fintype.card Axis * (2 * (3*m+1) * crease q A m (knits A m j (shift X y)))) := by
  let x := knits A m j (shift X y)
  have k := knit_flat (crease_nonneg q A m x) (crease_calm q A m x) hc
  have e : leg x 0 c (wide m) = cord A m j y X c * leg x (unit c) c (2*m) := by
    have a := leg_add x 0 c 1 (2*m)
    rw [leg_one,one_smul,zero_add] at a
    rw [show wide m = 1 + 2*m from add_comm _ _,a]
    rfl
  rw [e] at k
  refine (gap_tri q _ (cord A m j y X c * leg x (unit c) c (2*m)) _).trans (add_le_add ?_ ?_)
  · exact (gap_right q _ _ _).le
  · rw [level_sub_rev]
    exact k

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
  [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

/-- **The plaquettes of the lines of level j near any site.** -/
theorem _root_.Theory.WilsonVacuum.Limit.crease_small (h : Limit R ν β P) {A : Finset Axis} {m j n : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hb : ∀ c ∈ A, ∀ c' ∈ A, Fine P n (fun y => plaq (knits A m j (field R y)) 0 c c') δ)
    (X : Axis → ℤ) :
    Small P (2^(n+1)) (fun y => crease n A m (knits A m j (shift X (field R y)))) (tally m * δ) := by
  have := h.prob
  have one (w : Axis → ℤ) : ∀ c ∈ A, ∀ c' ∈ A,
      Small P (2^(n+1)) (fun y => curl n (knits A m j (shift X (field R y))) w c c') δ := fun c hc c' hc' =>
    (h.fine_move (F := fun y => plaq (knits A m j y) 0 c c') (hb c hc c' hc') (wide m ^ j • w + X)).small.of_eq
      fun y => by
        rw [← shift_shift,plaq_knits,zero_add]
        rfl
  refine (Small.sum (exponent_pos n) fun w _ => Small.sum (exponent_pos n) fun c hc =>
    Small.sum (exponent_pos n) fun c' hc' => one w c hc c' hc').mono ?_
  simp only [sum_const,nsmul_eq_mul]
  calc _ = ((brick A (3*m+1)).card : ℝ) * ((A.card : ℝ) * A.card) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (tally_ge A m) hδ

end

/-- **The paths are close to the lines.** -/
theorem _root_.Theory.WilsonVacuum.Limit.beak_fine [Extra] (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
      [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → ∀ {A : Finset Axis} {c : Axis}, c ∈ A → ∀ {j n : ℕ} {δ : ℕ → ℝ},
      (∀ i < j, ∀ c ∈ A, ∀ c' ∈ A, Fine P n (fun y => plaq (knits A m i (field R y)) 0 c c') (δ i)) →
      ∀ X : Axis → ℤ, Fine P n (fun y => (beak A m c j (field R y) X : Matrix N N ℂ) -
        (cord A m j (field R y) X c : Matrix N N ℂ)) (C * ∑ i ∈ range j, δ i) := by
  refine ⟨fee m,fee_pos m,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h A c hc j n δ hb X
  have := h.prob
  have cont (j : ℕ) : Continuous fun y : Cell → G => (beak A m c j (field R y) X : Matrix N N ℂ) -
      (cord A m j (field R y) X c : Matrix N N ℂ) :=
    (continuous_subtype_val.comp ((beak_cont A m c j X).comp (field_cont R))).sub
      (continuous_subtype_val.comp ((cord_cont A c m j X).comp (field_cont R)))
  induction j with
  | zero =>
    rw [range_zero,sum_empty,mul_zero]
    refine Fine.zero.of_eq fun y => ?_
    rw [cord_zero,beak,sub_self]
  | succ j ih =>
    have a := (ih fun i hi => hb i (hi.trans (Nat.lt_succ_self j))).small
    have d0 : 0 ≤ δ j := (hb j (Nat.lt_succ_self j) c hc c hc).nonneg
    have r := h.crease_small d0 (hb j (Nat.lt_succ_self j)) X
    have c0 : (0:ℝ) ≤ (2*m+1) * (Fintype.card Axis * (2 * (3*m+1))) := by positivity
    have s := (a.add (exponent_pos n) (r.const_mul c0)).mono (B := fee m * ∑ i ∈ range (j+1), δ i) (by
      rw [sum_range_succ,mul_add,fee]
      exact le_of_eq (by ring))
    refine Fine.of_small (cont (j+1)) s fun y => ?_
    refine (beak_step n hc m j (field R y) X).trans (le_of_eq ?_)
    ring

end
end Theory.WilsonBeakLevel
