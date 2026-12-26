import math.WilsonFatBox
import math.WilsonBend
import math.WilsonSize

/-!
# The bends of the fat lines near a site

`crimp A m x` is the sum of the bends of the field x over the plaquettes of the brick with the half
side 3m+1. So the field is flat up to `crimp A m x` near the origin (`crimp_flat`). For the lines of
level j near any site this sum is small if the bends at the origin are small (`Limit.crimp_small`),
because the measure does not change under translations.
-/

set_option autoImplicit false

namespace Theory.WilsonBeak
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The sum of the bends over a brick. -/
def crimp (A : Finset Axis) (m : ℕ) (x : Cell → Uni N) : ℝ :=
  ∑ w ∈ brick A (3*m+1), ∑ c ∈ A, ∑ c' ∈ A, bend x w c c'

theorem crimp_nonneg (A : Finset Axis) (m : ℕ) (x : Cell → Uni N) : 0 ≤ crimp A m x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => bend_nonneg _ _ _ _

theorem crimp_flat (A : Finset Axis) (m : ℕ) (x : Cell → Uni N) :
    Flat x A (3*m+1) (crimp A m x) := fun w hw c hc c' hc' => by
  have a := single_le_sum (f := fun c' => bend x w c c') (fun _ _ => bend_nonneg _ _ _ _) hc'
  have b := single_le_sum (f := fun c => ∑ c' ∈ A, bend x w c c')
    (fun _ _ => sum_nonneg fun _ _ => bend_nonneg _ _ _ _) hc
  have d := single_le_sum (f := fun w => ∑ c ∈ A, ∑ c' ∈ A, bend x w c c')
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => bend_nonneg _ _ _ _) hw
  exact a.trans (b.trans d)

/-- The bends of the lines of level j at a site are the bends at the origin after a translation. -/
theorem bend_knits (A : Finset Axis) (m j : ℕ) (y : Cell → Uni N) (X w : Axis → ℤ) (c c' : Axis) :
    bend (knits A m j (shift X y)) w c c' =
      bend (knits A m j (shift (wide m ^ j • w + X) y)) 0 c c' := by
  rw [← shift_shift,knits_shift,bend_shift,zero_add]

theorem brick_sub (A : Finset Axis) (r : ℕ) : brick A r ⊆ brick univ r := fun b hb => by
  rw [mem_brick] at hb ⊢
  intro c
  have a := hb c
  rw [ite_eq_left (mem_univ c)]
  split_ifs at a <;> omega

/-- The number of terms of the sum `crimp`, for the largest set of axes. -/
def tally (m : ℕ) : ℝ := (brick (univ : Finset Axis) (3*m+1)).card * (Fintype.card Axis)^2

theorem tally_pos (m : ℕ) : 0 < tally m := by
  have a : 0 < (brick (univ : Finset Axis) (3*m+1)).card := card_pos.mpr ⟨0,zero_brick⟩
  have b : 0 < Fintype.card Axis := Fintype.card_pos
  unfold tally
  positivity

theorem tally_ge (A : Finset Axis) (m : ℕ) :
    ((brick A (3*m+1)).card : ℝ) * ((A.card : ℝ) * A.card) ≤ tally m := by
  have a : ((brick A (3*m+1)).card : ℝ) ≤ (brick (univ : Finset Axis) (3*m+1)).card := by
    exact_mod_cast card_le_card (brick_sub A _)
  have b : (A.card : ℝ) ≤ Fintype.card Axis := by exact_mod_cast card_le_univ A
  rw [tally,sq]
  exact mul_le_mul a (mul_le_mul b b (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    (Nat.cast_nonneg _)

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The bends of the lines of level j near any site.** -/
theorem _root_.Theory.WilsonVacuum.Limit.crimp_small (h : Limit R ν β P) {A : Finset Axis}
    {m j q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ c ∈ A, ∀ c' ∈ A, Small P q (fun x => bend (knits A m j (field R x)) 0 c c') δ)
    (X : Axis → ℤ) :
    Small P q (fun x => crimp A m (knits A m j (shift X (field R x)))) (tally m * δ) := by
  have one (w : Axis → ℤ) : ∀ c ∈ A, ∀ c' ∈ A,
      Small P q (fun x => bend (knits A m j (shift X (field R x))) w c c') δ := fun c hc c' hc' =>
    ((hb c hc c' hc').comp (h.translate (wide m ^ j • w + X))).of_eq fun x =>
      bend_knits _ _ _ _ _ _ _ _
  refine (Small.sum hq fun w _ => Small.sum hq fun c hc => Small.sum hq fun c' hc' =>
    one w c hc c' hc').mono ?_
  simp only [sum_const,nsmul_eq_mul]
  calc _ = ((brick A (3*m+1)).card : ℝ) * ((A.card : ℝ) * A.card) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (tally_ge A m) hδ

end

end
end Theory.WilsonBeak
