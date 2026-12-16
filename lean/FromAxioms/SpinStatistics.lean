import Mathlib
import FromAxioms.Horizon
import FromAxioms.Spin

/-!
# Spin and statistics, and why antimatter exists

Step 8 of the page cites two results of quantum field theory. Particles whose spin is a
whole number are bosons, and particles whose spin is a whole number plus one half are
fermions. And every particle has an antiparticle of the same mass. This file checks the core
of the standard proof of both.

## The argument in words

A free field is a sum of two parts. One part removes a particle. The other part creates an
antiparticle. causal locality says that two measurements at spacelike separation cannot disturb each
other. For the field this means that one combination of numbers must vanish whenever `x` is
spacelike:

  `|κ|² D(x) + ζ ε |λ|² D(-x) = 0`.

Here `κ` and `λ` are the weights of the two parts of the field, and `D` is the two-point
function of the field. The sign `ε` is `+1` if the spin sum is even in the momentum and `-1`
if it is odd. The sign `ζ` is `-1` if two field values commute (bosons) and `+1` if they
anticommute (fermions).

The file proves the three facts that turn this into the theorem.

1. Geometry. A spacelike vector can be turned into its opposite by a change of frame that
   keeps the direction of time and involves no mirror. A vector inside or on the light cone
   cannot. So a function on which all observers agree takes the same value at `x` and at
   `-x` when `x` is spacelike.
2. Spin sums. For spin 0 the sum is `1`, which is even. For spin 1/2 it is
   `E - p₁ σ₁ - p₂ σ₂ - p₃ σ₃`, which is odd. For spin 1 with mass it is `η + p pᵀ / m²`,
   which is even.
3. Algebra. If `D(-x) = D(x)` and `D(x) ≠ 0`, the combination above vanishes only if
   `ζ ε = -1` and `|κ| = |λ|`. The first says that an even spin sum goes with bosons and an
   odd one with fermions. The second says that the antiparticle part cannot be left out.

## What is taken as given

Three inputs come from quantum field theory. They are cited. They are not proved here.

* The form of the combination written above. It comes from writing a free field as a sum
  over momenta.
* That the spin sum of the antiparticle part is `ε` times the spin sum of the particle part
  at the opposite momentum, where `ε` is the parity of the spin sum.
* That the two-point function `D` is not zero at spacelike separation.
* For Pauli's argument from the energy bound: that one mode of a spin 1/2 field with frequency `ω` has the
  energy `ω (a† a - b b†)`, with the minus sign on the antiparticle term. This is
  `modeEnergy` and `modeEnergyMap` below (Pauli 1940; Weinberg, sections 5.2 and 7.5).

## Main results

* `spacelike_can_be_reversed`: a spacelike vector is sent to its opposite by a proper change
  of frame that keeps the direction of time.
* `timelike_cannot_be_reversed`: no change of frame that keeps the direction of time does
  this to a vector inside or on the light cone.
* `invariant_function_even_on_spacelike`: a function that every observer agrees on is even
  on spacelike vectors. `evenness_fails_inside_the_light_cone` shows that it need not be
  even elsewhere.
* `scalarSum_even`, `weylSum_odd`, `vectorSum_even`: the parity of the spin sums for spin 0,
  spin 1/2 and spin 1. `weylSum_sq`, `weylSum_eq_outer`: the spin 1/2 sum is what its name
  says.
* `causality_forces_statistics_and_antimatter`: the algebra.
  `even_spin_sum_forces_commutator`, `odd_spin_sum_forces_anticommutator` and
  `antiparticle_cannot_be_dropped` read off its three consequences.
* `spin_zero_needs_commutator`, `spin_half_needs_anticommutator`: the two cases of Step 8.
* `fermion_energy_has_a_floor`, `commutator_energy_has_no_floor`: Pauli's argument from the energy bound
  for spin 1/2. `fermion_mode_exists` and `boson_mode_exists` show that both rules can be
  met. `modeEnergy_has_a_floor` and `modeEnergyMap_no_floor` state the same two facts for the
  named mode energy `ω (a† a - b b†)`, and `modeEnergyMap_no_floor_assumptions_hold` shows
  that the assumptions of the second can be met.
-/

namespace FromAxioms.SpinStatistics

open Matrix
open FromAxioms.Horizon (eta)
open FromAxioms.Spin (σx σy σz)
open scoped ComplexOrder

noncomputable section

/-! ## Spacetime vectors and changes of frame -/

/-- The product of two spacetime vectors, `-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃`. -/
def mink (u v : Fin 4 → ℝ) : ℝ := -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- The interval of a spacetime vector `(t, x, y, z)`, which is `-t² + x² + y² + z²`. It is
positive for a spacelike vector, negative for a timelike one, and zero on the light cone. -/
def interval (x : Fin 4 → ℝ) : ℝ := -(x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2

/-- A change of frame is a matrix that keeps the metric of special relativity. -/
def IsFrameChange (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * eta * Λ = eta

/-- A change of frame is proper if it involves no mirror. -/
def IsProper (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λ.det = 1

/-- A change of frame keeps the direction of time if its time-time entry is at least 1. -/
def KeepsTime (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := 1 ≤ Λ 0 0

/-- The metric applied to a vector flips the sign of its time entry. -/
theorem eta_mulVec (u : Fin 4 → ℝ) : eta *ᵥ u = ![-(u 0), u 1, u 2, u 3] := by
  ext i
  fin_cases i <;> simp [eta, mulVec, dotProduct, Fin.sum_univ_four]

/-- The metric is its own inverse. -/
theorem eta_mul_eta : eta * eta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Fin.sum_univ_four]

/-- The product of a vector with itself is its interval. -/
theorem mink_self (x : Fin 4 → ℝ) : mink x x = interval x := by
  simp only [mink, interval]
  ring

/-- The interval written with the metric. -/
theorem interval_eq (x : Fin 4 → ℝ) : interval x = x ⬝ᵥ (eta *ᵥ x) := by
  simp [interval, eta_mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- A vector and its opposite have the same interval. -/
theorem interval_neg (x : Fin 4 → ℝ) : interval (-x) = interval x := by
  simp [interval]

/-- **A change of frame keeps the interval.** This is why the name fits. -/
theorem frame_change_keeps_interval (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ)
    (x : Fin 4 → ℝ) : interval (Λ *ᵥ x) = interval x := by
  rw [interval_eq, interval_eq, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose Λ x,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    show Λᵀ * eta * Λ = eta from hΛ]

/-! ## Mirrors -/

/-- The mirror along a direction `u`. It turns `u` around and leaves alone every vector at
right angles to `u`. -/
def mirror (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + vecMulVec (-(2 / interval u) • u) (eta *ᵥ u)

/-- What a mirror does to a vector. -/
theorem mirror_mulVec (u v : Fin 4 → ℝ) :
    mirror u *ᵥ v = v - (2 * mink u v / interval u) • u := by
  ext i
  fin_cases i <;>
    simp [mirror, mulVec, dotProduct, Fin.sum_univ_four, eta_mulVec, mink, Matrix.one_apply] <;>
    ring

/-- A matrix that keeps the product of every two vectors is a change of frame. -/
theorem isFrameChange_of_mink (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ v w, mink (Λ *ᵥ v) (Λ *ᵥ w) = mink v w) : IsFrameChange Λ := by
  unfold IsFrameChange
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  fin_cases i <;> fin_cases j <;>
    simp [mink, Matrix.mul_apply, Fin.sum_univ_four, eta, mulVec, dotProduct,
      Pi.single_apply] at hij ⊢ <;>
    linear_combination hij

/-- A mirror keeps the product of every two vectors. -/
theorem mirror_keeps_mink (u : Fin 4 → ℝ) (hu : interval u ≠ 0) (v w : Fin 4 → ℝ) :
    mink (mirror u *ᵥ v) (mirror u *ᵥ w) = mink v w := by
  have hN : mink u u ≠ 0 := by rwa [mink_self]
  have key : ∀ a b : ℝ, mink (v - a • u) (w - b • u)
      = mink v w - b * mink u v - a * mink u w + a * b * mink u u := by
    intro a b
    simp only [mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [mirror_mulVec, mirror_mulVec, key, ← mink_self]
  field_simp
  ring

/-- A mirror is a change of frame. -/
theorem mirror_lorentz (u : Fin 4 → ℝ) (hu : interval u ≠ 0) : IsFrameChange (mirror u) :=
  isFrameChange_of_mink _ (mirror_keeps_mink u hu)

/-- A mirror has determinant `-1`. -/
theorem mirror_det (u : Fin 4 → ℝ) (hu : interval u ≠ 0) : (mirror u).det = -1 := by
  have h : (eta *ᵥ u) ⬝ᵥ u = interval u := by
    simp [interval, eta_mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [mirror, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, h,
    smul_eq_mul]
  field_simp
  ring

/-! ## Spacelike vectors can be reversed, timelike vectors cannot -/

/-- **Spacelike separations have no direction.** If `x` is spacelike, some change of frame
sends `x` to `-x`. That change of frame involves no mirror and keeps the direction of time.
It is made of two mirrors, one along `x` and one along a second spacelike direction at right
angles to `x`. Together they are a half turn. -/
theorem spacelike_can_be_reversed (x : Fin 4 → ℝ) (hx : 0 < interval x) :
    ∃ Λ : Matrix (Fin 4) (Fin 4) ℝ,
      IsFrameChange Λ ∧ IsProper Λ ∧ KeepsTime Λ ∧ Λ *ᵥ x = -x := by
  -- a second spacelike direction, at right angles to `x`, with no time entry
  obtain ⟨w, hw0, hwx, hww⟩ : ∃ w : Fin 4 → ℝ, w 0 = 0 ∧ mink w x = 0 ∧ 0 < interval w := by
    by_cases h : x 1 = 0 ∧ x 2 = 0
    · refine ⟨![0, 1, 0, 0], by simp, ?_, ?_⟩
      · simp [mink, h.1]
      · simp [interval]
    · refine ⟨![0, -x 2, x 1, 0], by simp, ?_, ?_⟩
      · simp [mink]
        ring
      · have hpos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
          rcases not_and_or.mp h with h1 | h2
          · have := sq_pos_of_ne_zero h1
            have := sq_nonneg (x 2)
            linarith
          · have := sq_pos_of_ne_zero h2
            have := sq_nonneg (x 1)
            linarith
        simp [interval]
        linarith
  refine ⟨mirror x * mirror w, ?_, ?_, ?_, ?_⟩
  · -- two changes of frame make a change of frame
    have h1 : (mirror x)ᵀ * eta * mirror x = eta := mirror_lorentz x hx.ne'
    have h2 : (mirror w)ᵀ * eta * mirror w = eta := mirror_lorentz w hww.ne'
    unfold IsFrameChange
    calc (mirror x * mirror w)ᵀ * eta * (mirror x * mirror w)
        = (mirror w)ᵀ * ((mirror x)ᵀ * eta * mirror x) * mirror w := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = eta := by rw [h1, h2]
  · -- two mirrors make no mirror
    unfold IsProper
    rw [Matrix.det_mul, mirror_det x hx.ne', mirror_det w hww.ne']
    norm_num
  · -- the direction of time is kept
    have hcol : ∀ k, mirror w k 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) k 0 := by
      intro k
      simp [mirror, eta_mulVec, hw0]
    have h00 : (mirror x * mirror w) 0 0 = 1 + 2 * (x 0) ^ 2 / interval x := by
      rw [Matrix.mul_apply]
      simp only [hcol]
      simp [mirror, eta_mulVec, Matrix.one_apply]
      ring
    unfold KeepsTime
    rw [h00]
    have : 0 ≤ 2 * (x 0) ^ 2 / interval x := by positivity
    linarith
  · -- the half turn reverses `x`
    have hne : interval x ≠ 0 := hx.ne'
    have h1 : mirror w *ᵥ x = x := by
      rw [mirror_mulVec, hwx]
      simp
    have h2 : mirror x *ᵥ x = -x := by
      have h : 2 * interval x / interval x = 2 := by field_simp
      rw [mirror_mulVec, mink_self, h]
      ext i
      simp
      ring
    rw [← Matrix.mulVec_mulVec, h1, h2]

/-- The rows of a change of frame obey the same rule as its columns. -/
theorem frame_change_rows (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ) :
    Λ * eta * Λᵀ = eta := by
  have h1 : eta * Λᵀ * eta * Λ = 1 := by
    calc eta * Λᵀ * eta * Λ = eta * (Λᵀ * eta * Λ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [show Λᵀ * eta * Λ = eta from hΛ, eta_mul_eta]
  have h2 : Λ * (eta * Λᵀ * eta) = 1 := mul_eq_one_comm.mp h1
  calc Λ * eta * Λᵀ = Λ * eta * Λᵀ * (eta * eta) := by rw [eta_mul_eta, Matrix.mul_one]
    _ = Λ * (eta * Λᵀ * eta) * eta := by simp only [Matrix.mul_assoc]
    _ = eta := by rw [h2, Matrix.one_mul]

/-- The first row of a change of frame has interval `-1`. -/
theorem frame_change_first_row (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ) :
    -(Λ 0 0) ^ 2 + (Λ 0 1) ^ 2 + (Λ 0 2) ^ 2 + (Λ 0 3) ^ 2 = -1 := by
  have h := congrFun (congrFun (frame_change_rows Λ hΛ) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four, eta] at h
  linear_combination h

/-- **Past and future keep their meaning.** Take a change of frame that keeps the direction
of time, and a vector inside or on the light cone. If the vector points to the future, so
does its image. If it points to the past, so does its image. -/
theorem time_component_keeps_sign (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ)
    (ht : KeepsTime Λ) (x : Fin 4 → ℝ) (hx : interval x ≤ 0) :
    (0 < x 0 → 0 < (Λ *ᵥ x) 0) ∧ (x 0 < 0 → (Λ *ᵥ x) 0 < 0) := by
  have hrow := frame_change_first_row Λ hΛ
  have ha : (1 : ℝ) ≤ Λ 0 0 := ht
  have hcomp : (Λ *ᵥ x) 0 = Λ 0 0 * x 0 + (Λ 0 1 * x 1 + Λ 0 2 * x 2 + Λ 0 3 * x 3) := by
    simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring
  obtain ⟨s, hs⟩ : ∃ s, s = Λ 0 1 * x 1 + Λ 0 2 * x 2 + Λ 0 3 * x 3 := ⟨_, rfl⟩
  have hx' : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≤ (x 0) ^ 2 := by
    unfold interval at hx
    linarith
  -- Cauchy and Schwarz for the space parts
  have hCS : s ^ 2 ≤ ((Λ 0 1) ^ 2 + (Λ 0 2) ^ 2 + (Λ 0 3) ^ 2)
      * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) := by
    rw [hs]
    nlinarith [sq_nonneg (Λ 0 1 * x 2 - Λ 0 2 * x 1), sq_nonneg (Λ 0 1 * x 3 - Λ 0 3 * x 1),
      sq_nonneg (Λ 0 2 * x 3 - Λ 0 3 * x 2)]
  have hb : (Λ 0 1) ^ 2 + (Λ 0 2) ^ 2 + (Λ 0 3) ^ 2 = (Λ 0 0) ^ 2 - 1 := by linarith
  have hb0 : 0 ≤ (Λ 0 0) ^ 2 - 1 := by nlinarith
  have hs2 : s ^ 2 ≤ ((Λ 0 0) ^ 2 - 1) * (x 0) ^ 2 := by
    rw [hb] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_left hx' hb0)
  rw [hcomp, ← hs]
  constructor
  · intro h0
    have hlt : s ^ 2 < (Λ 0 0 * x 0) ^ 2 := by nlinarith [sq_pos_of_pos h0]
    have hpos : 0 ≤ Λ 0 0 * x 0 := by positivity
    have := (abs_lt_of_sq_lt_sq' hlt hpos).1
    linarith
  · intro h0
    have hlt : s ^ 2 < (-(Λ 0 0 * x 0)) ^ 2 := by nlinarith [sq_pos_of_neg h0]
    have hpos : 0 ≤ -(Λ 0 0 * x 0) := by nlinarith
    have := (abs_lt_of_sq_lt_sq' hlt hpos).2
    linarith

/-- A nonzero vector inside or on the light cone has a nonzero time entry. -/
theorem time_entry_ne_zero (x : Fin 4 → ℝ) (hx : interval x ≤ 0) (hx0 : x ≠ 0) : x 0 ≠ 0 := by
  intro h0
  apply hx0
  unfold interval at hx
  rw [h0] at hx
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- **Timelike separations have a direction.** No change of frame that keeps the direction
of time sends a nonzero vector inside or on the light cone to its opposite. Cause and effect
keep their order. -/
theorem timelike_cannot_be_reversed (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ)
    (ht : KeepsTime Λ) (x : Fin 4 → ℝ) (hx : interval x ≤ 0) (hx0 : x ≠ 0) :
    Λ *ᵥ x ≠ -x := by
  intro h
  have h0 : (Λ *ᵥ x) 0 = -(x 0) := by rw [h]; rfl
  obtain ⟨hpos, hneg⟩ := time_component_keeps_sign Λ hΛ ht x hx
  rcases lt_or_gt_of_ne (time_entry_ne_zero x hx hx0) with hlt | hgt
  · have := hneg hlt
    linarith
  · have := hpos hgt
    linarith

/-! ## Functions that all observers agree on -/

/-- **A function that all observers agree on is even at spacelike separation.** Let `D`
take the same value on a vector and on its image under every proper change of frame that
keeps the direction of time. Then `D (-x) = D x` for every spacelike `x`. -/
theorem invariant_function_even_on_spacelike {β : Type*} (D : (Fin 4 → ℝ) → β)
    (hD : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) : D (-x) = D x := by
  obtain ⟨Λ, h1, h2, h3, h4⟩ := spacelike_can_be_reversed x hx
  rw [← h4, hD Λ h1 h2 h3]

/-- A function that tells the future from the past inside the light cone. -/
def timeSign (x : Fin 4 → ℝ) : ℝ := if interval x < 0 then (if 0 < x 0 then 1 else -1) else 0

/-- All observers agree on `timeSign`. -/
theorem timeSign_invariant (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsFrameChange Λ)
    (ht : KeepsTime Λ) (x : Fin 4 → ℝ) : timeSign (Λ *ᵥ x) = timeSign x := by
  unfold timeSign
  rw [frame_change_keeps_interval Λ hΛ x]
  by_cases hx : interval x < 0
  · have hne : x 0 ≠ 0 := by
      intro h0
      unfold interval at hx
      rw [h0] at hx
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    obtain ⟨hpos, hneg⟩ := time_component_keeps_sign Λ hΛ ht x hx.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hneg hlt
      simp [hx, not_lt.mpr hlt.le, not_lt.mpr h1.le]
    · have h1 := hpos hgt
      simp [hx, hgt, h1]
  · simp [hx]

/-- **Inside the light cone evenness can fail.** Some function that all observers agree on
takes different values at `x` and at `-x` for every timelike `x`. So the theorem above is
special to spacelike separations. -/
theorem evenness_fails_inside_the_light_cone :
    ∃ D : (Fin 4 → ℝ) → ℝ,
      (∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
        ∀ x, D (Λ *ᵥ x) = D x) ∧
      ∀ x, interval x < 0 → D (-x) ≠ D x := by
  refine ⟨timeSign, fun Λ hΛ _ ht x => timeSign_invariant Λ hΛ ht x, ?_⟩
  intro x hx
  have hne : x 0 ≠ 0 := by
    intro h0
    unfold interval at hx
    rw [h0] at hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx' : interval (-x) < 0 := by rw [interval_neg]; exact hx
  unfold timeSign
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (0 : ℝ) < (-x) 0 := by simpa using hlt
    simp only [hx', hx, if_true, h1, not_lt.mpr hlt.le, if_false]
    norm_num
  · have h1 : ¬ (0 : ℝ) < (-x) 0 := by simpa using hgt.le
    simp only [hx', hx, if_true, h1, hgt, if_false]
    norm_num

/-! ## Spin sums -/

/-- The spin sum of a field of spin 0. It is the number 1 at every momentum. -/
def scalarSum (_p : Fin 4 → ℝ) : ℂ := 1

/-- **Spin 0: the spin sum is even.** -/
theorem scalarSum_even (p : Fin 4 → ℝ) : scalarSum (-p) = scalarSum p := rfl

/-- The spin sum of a two-component field of spin 1/2, at the momentum `p = (E, p₁, p₂, p₃)`.
It is `E - p₁ σ₁ - p₂ σ₂ - p₃ σ₃`. -/
def weylSum (p : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((p 1 : ℂ) • σx + (p 2 : ℂ) • σy + (p 3 : ℂ) • σz)

/-- **Spin 1/2: the spin sum is odd.** -/
theorem weylSum_odd (p : Fin 4 → ℝ) : weylSum (-p) = -weylSum p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylSum, σx, σy, σz] <;> ring

/-- The spin 1/2 sum is Hermitian. -/
theorem weylSum_isHermitian (p : Fin 4 → ℝ) : (weylSum p).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylSum, σx, σy, σz, Matrix.conjTranspose_apply]

/-- The trace of the spin 1/2 sum is twice the energy. -/
theorem weylSum_trace (p : Fin 4 → ℝ) : (weylSum p).trace = 2 * (p 0 : ℂ) := by
  simp [weylSum, σx, σy, σz, Matrix.trace_fin_two]
  ring

/-- **On the light cone the spin 1/2 sum is a projector.** For a massless momentum, the sum
times itself is `2E` times the sum. So the sum divided by `2E` projects onto one state, the
state of negative helicity. -/
theorem weylSum_sq (p : Fin 4 → ℝ) (hp : interval p = 0) :
    weylSum p * weylSum p = (2 * (p 0 : ℂ)) • weylSum p := by
  have hc : -(p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + (p 3 : ℂ) ^ 2 = 0 := by
    unfold interval at hp
    exact_mod_cast hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylSum, σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination hc - (p 2 : ℂ) ^ 2 * Complex.I_sq
      | linear_combination (0 : ℂ) * hc

/-- **The spin 1/2 sum is the sum over spin states.** On the light cone there is one spin
state `u` for each momentum. It is the state on which `p₁ σ₁ + p₂ σ₂ + p₃ σ₃` gives `-E`, and
it is scaled so that its length squared is `2E`. Its outer product with itself is exactly
`weylSum p`. -/
theorem weylSum_eq_outer (p : Fin 4 → ℝ) (hp : interval p = 0) (u : Fin 2 → ℂ)
    (hu : ((p 1 : ℂ) • σx + (p 2 : ℂ) • σy + (p 3 : ℂ) • σz) *ᵥ u = (-(p 0 : ℂ)) • u)
    (hnorm : star u ⬝ᵥ u = 2 * (p 0 : ℂ)) :
    vecMulVec u (star u) = weylSum p := by
  have hMu : weylSum p *ᵥ u = (2 * (p 0 : ℂ)) • u := by
    rw [weylSum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu]
    ext i
    simp
    ring
  have hMM := weylSum_sq p hp
  have hMH : (weylSum p)ᴴ = weylSum p := weylSum_isHermitian p
  have hUH : (vecMulVec u (star u))ᴴ = vecMulVec u (star u) := by
    rw [conjTranspose_vecMulVec, star_star]
  have hUU : vecMulVec u (star u) * vecMulVec u (star u)
      = (2 * (p 0 : ℂ)) • vecMulVec u (star u) := by
    rw [vecMulVec_mul_vecMulVec, hnorm, vecMulVec_smul]
  have hMU : weylSum p * vecMulVec u (star u) = (2 * (p 0 : ℂ)) • vecMulVec u (star u) := by
    rw [mul_vecMulVec, hMu, smul_vecMulVec]
  have hUM : vecMulVec u (star u) * weylSum p = (2 * (p 0 : ℂ)) • vecMulVec u (star u) := by
    have h := congrArg conjTranspose hMU
    rw [conjTranspose_mul, hUH, hMH, conjTranspose_smul, hUH] at h
    rw [h]
    simp
  -- the difference is Hermitian, has trace zero, and its square is a multiple of itself
  have hX : weylSum p - vecMulVec u (star u) = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    have hXH : (weylSum p - vecMulVec u (star u))ᴴ = weylSum p - vecMulVec u (star u) := by
      rw [conjTranspose_sub, hMH, hUH]
    have hXX : (weylSum p - vecMulVec u (star u)) * (weylSum p - vecMulVec u (star u))
        = (2 * (p 0 : ℂ)) • (weylSum p - vecMulVec u (star u)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hMM, hUU, hMU, hUM, smul_sub]
      abel
    rw [hXH, hXX, trace_smul, trace_sub, weylSum_trace, trace_vecMulVec, dotProduct_comm, hnorm]
    simp
  exact (sub_eq_zero.mp hX).symm

/-- The spin sum of a field of spin 1 with mass `m`, at the momentum `p`. It is
`η + p pᵀ / m²`, with `p` written as the column `(E, p₁, p₂, p₃)`. -/
def vectorSum (m : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  eta + (1 / m ^ 2) • vecMulVec p p

/-- **Spin 1: the spin sum is even.** -/
theorem vectorSum_even (m : ℝ) (p : Fin 4 → ℝ) : vectorSum m (-p) = vectorSum m p := by
  ext i j
  simp [vectorSum, vecMulVec_apply]

/-- What the spin 1 sum does to a vector. -/
theorem vectorSum_mulVec (m : ℝ) (p v : Fin 4 → ℝ) :
    vectorSum m p *ᵥ (eta *ᵥ v) = v + (mink p v / m ^ 2) • p := by
  ext i
  fin_cases i <;>
    simp [vectorSum, eta, mulVec, dotProduct, Fin.sum_univ_four, mink, vecMulVec_apply] <;>
    ring

/-- **On the mass shell the spin 1 sum kills the momentum.** A particle of spin 1 with mass
has three spin states, not four. The direction along the momentum is missing. The sum acts
on the momentum with its time entry flipped, which is `eta *ᵥ p`. The mass shell is the
condition `-E² + p₁² + p₂² + p₃² = -m²`. -/
theorem vectorSum_transverse (m : ℝ) (hm : m ≠ 0) (p : Fin 4 → ℝ) (hp : interval p = -m ^ 2) :
    vectorSum m p *ᵥ (eta *ᵥ p) = 0 := by
  have h : -m ^ 2 / m ^ 2 = -1 := by field_simp
  rw [vectorSum_mulVec, mink_self, hp, h]
  simp

/-! ## The algebra of causality -/

/-- **Causality fixes the statistics and forces antimatter.** Let `D` be even on spacelike
vectors and not zero at the spacelike vector `x`. Let the particle part of a field have the
weight `κ` and the antiparticle part the weight `lam`, not both zero. Let `ε` be the parity
of the spin sum, and let `ζ` be `-1` for a commutator and `+1` for an anticommutator.

If the combination `|κ|² D(x) + ζ ε |lam|² D(-x)` vanishes, then `ζ ε = -1` and the two
weights have the same size. -/
theorem causality_forces_statistics_and_antimatter
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0)
    (ε ζ : ℝ) (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖ := by
  rw [hD x hx] at hcausal
  have h1 : ((‖κ‖ ^ 2 + ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D x = 0 := by
    push_cast at hcausal ⊢
    linear_combination hcausal
  have h2 : ‖κ‖ ^ 2 + ζ * ε * ‖lam‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact_mod_cast h
    · exact absurd h hDx
  have hprod : ζ * ε = 1 ∨ ζ * ε = -1 := by
    rcases hε with rfl | rfl <;> rcases hζ with rfl | rfl <;> norm_num
  rcases hprod with h | h
  · -- a sum of two squares vanishes only if both do, and then there is no field
    exfalso
    rw [h, one_mul] at h2
    have hk : ‖κ‖ ^ 2 = 0 := by linarith [sq_nonneg ‖κ‖, sq_nonneg ‖lam‖]
    have hl : ‖lam‖ ^ 2 = 0 := by linarith [sq_nonneg ‖κ‖, sq_nonneg ‖lam‖]
    rcases hfield with hκ | hlam
    · exact hκ (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hk))
    · exact hlam (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hl))
  · refine ⟨h, ?_⟩
    rw [h] at h2
    have hsq : ‖κ‖ ^ 2 = ‖lam‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The converse. With `ζ ε = -1` and weights of the same size the combination does vanish
at every spacelike `x`. So the conditions found above are exactly the ones needed. -/
theorem causality_holds_of_statistics
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (κ lam : ℂ) (ε ζ : ℝ)
    (hsign : ζ * ε = -1) (hweights : ‖κ‖ = ‖lam‖) :
    ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0 := by
  rw [hD x hx, hsign, hweights]
  push_cast
  ring

/-- **An even spin sum forces the commutator.** Fields whose spin sum is even must commute at
spacelike separation. Their particles are bosons. -/
theorem even_spin_sum_forces_commutator
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * 1 * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    ζ = -1 := by
  have h := (causality_forces_statistics_and_antimatter D hD x hx hDx κ lam hfield 1 ζ
    (Or.inl rfl) hζ hcausal).1
  linarith

/-- **An odd spin sum forces the anticommutator.** Fields whose spin sum is odd must
anticommute at spacelike separation. Their particles are fermions. -/
theorem odd_spin_sum_forces_anticommutator
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * -1 * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    ζ = 1 := by
  have h := (causality_forces_statistics_and_antimatter D hD x hx hDx κ lam hfield (-1) ζ
    (Or.inr rfl) hζ hcausal).1
  linarith

/-- **The antiparticle part cannot be dropped.** A field that obeys causality contains both
parts, with weights of the same size. Every particle comes with an antiparticle. -/
theorem antiparticle_cannot_be_dropped
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0)
    (ε ζ : ℝ) (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    κ ≠ 0 ∧ lam ≠ 0 := by
  have h := (causality_forces_statistics_and_antimatter D hD x hx hDx κ lam hfield ε ζ
    hε hζ hcausal).2
  rcases hfield with hκ | hlam
  · refine ⟨hκ, fun h0 => hκ ?_⟩
    rw [h0, norm_zero] at h
    exact norm_eq_zero.mp h
  · refine ⟨fun h0 => hlam ?_, hlam⟩
    rw [h0, norm_zero] at h
    exact norm_eq_zero.mp h.symm

/-- **From agreement between observers to statistics.** The same conclusion, starting one
step earlier. Here `D` is only assumed to be a function on which all observers agree. That
it is even at spacelike separation is then a theorem, not an assumption. -/
theorem statistics_from_frame_invariance
    (D : (Fin 4 → ℝ) → ℂ)
    (hD : ∀ Λ : Matrix (Fin 4) (Fin 4) ℝ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ →
      ∀ x, D (Λ *ᵥ x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0)
    (ε ζ : ℝ) (hε : ε = 1 ∨ ε = -1) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    ζ * ε = -1 ∧ ‖κ‖ = ‖lam‖ :=
  causality_forces_statistics_and_antimatter D
    (fun y hy => invariant_function_even_on_spacelike D hD y hy) x hx hDx κ lam hfield ε ζ
    hε hζ hcausal

/-- **Spin 0 goes with the commutator.** Let `ε` be the parity of the spin 0 sum. Then
causality forces `ζ = -1`, and the two weights have the same size. A particle of spin 0 is a
boson and has an antiparticle. -/
theorem spin_zero_needs_commutator
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0)
    (ε ζ : ℝ) (hparity : ∀ p, scalarSum (-p) = (ε : ℂ) * scalarSum p) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    ζ = -1 ∧ ‖κ‖ = ‖lam‖ := by
  have hε : ε = 1 := by
    have h := hparity 0
    simp only [scalarSum, mul_one] at h
    exact_mod_cast h.symm
  subst hε
  obtain ⟨h1, h2⟩ := causality_forces_statistics_and_antimatter D hD x hx hDx κ lam hfield 1 ζ
    (Or.inl rfl) hζ hcausal
  exact ⟨by linarith, h2⟩

/-- **Spin 1/2 goes with the anticommutator.** Let `ε` be the parity of the spin 1/2 sum.
Then causality forces `ζ = 1`, and the two weights have the same size. A particle of
spin 1/2 is a fermion and has an antiparticle. With `Exchange.pauli_exclusion` this is the
exclusion principle. -/
theorem spin_half_needs_anticommutator
    (D : (Fin 4 → ℝ) → ℂ) (hD : ∀ x, 0 < interval x → D (-x) = D x)
    (x : Fin 4 → ℝ) (hx : 0 < interval x) (hDx : D x ≠ 0)
    (κ lam : ℂ) (hfield : κ ≠ 0 ∨ lam ≠ 0)
    (ε ζ : ℝ) (hparity : ∀ p, weylSum (-p) = (ε : ℂ) • weylSum p) (hζ : ζ = 1 ∨ ζ = -1)
    (hcausal : ((‖κ‖ ^ 2 : ℝ) : ℂ) * D x + ((ζ * ε * ‖lam‖ ^ 2 : ℝ) : ℂ) * D (-x) = 0) :
    ζ = 1 ∧ ‖κ‖ = ‖lam‖ := by
  have hε : ε = -1 := by
    have h := congrFun (congrFun (hparity ![1, 0, 0, 0]) 0) 0
    simp [weylSum, σx, σy, σz] at h
    exact_mod_cast h.symm
  subst hε
  obtain ⟨h1, h2⟩ := causality_forces_statistics_and_antimatter D hD x hx hDx κ lam hfield
    (-1) ζ (Or.inr rfl) hζ hcausal
  exact ⟨by linarith, h2⟩

/-! ## Pauli's argument from the energy

For spin 1/2 there is a second road to the same answer, and it uses the energy bound. One mode of the field
has the energy `ω (a† a - b b†)`. Here `a` removes a particle and `b` removes an
antiparticle. The second term comes with a minus sign. This form of the energy is taken from
quantum field theory and is not derived here. It is named `modeEnergy` below. What happens
next depends on the rule that `b` and `b†` obey.
-/

/-- With the rule of fermions, `b b† + b† b = 1`, the minus sign turns around:
`-b b†` is `b† b - 1`. -/
theorem anticommutation_turns_the_sign {n : Type*} [Fintype n] [DecidableEq n]
    (b : Matrix n n ℂ) (hb : b * bᴴ + bᴴ * b = 1) : -(b * bᴴ) = bᴴ * b - 1 := by
  rw [← hb]
  abel

/-- **With the rule of fermions the energy has a floor.** The energy of one mode, divided by
`ω` and raised by one, is `a† a - b b† + 1`. With `b b† + b† b = 1` this is `a† a + b† b`,
which is never negative. So the energy is never below `-ω`, and the energy bound holds. -/
theorem fermion_energy_has_a_floor {n : Type*} [Fintype n] [DecidableEq n]
    (a b : Matrix n n ℂ) (hb : b * bᴴ + bᴴ * b = 1) : (aᴴ * a - b * bᴴ + 1).PosSemidef := by
  have h : aᴴ * a - b * bᴴ + 1 = aᴴ * a + bᴴ * b := by
    rw [← hb]
    abel
  rw [h]
  exact (posSemidef_conjTranspose_mul_self a).add (posSemidef_conjTranspose_mul_self b)

/-- The rule of fermions can be met. Two levels are enough. -/
theorem fermion_mode_exists : ∃ b : Matrix (Fin 2) (Fin 2) ℂ, b * bᴴ + bᴴ * b = 1 := by
  refine ⟨!![0, 1; 0, 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, vecMul, dotProduct]

/-- **With the rule of bosons the same energy has no floor.** Suppose instead that
`b b† - b† b = 1`, and that some state is empty of antiparticles. Then for every whole number
`n` the term `-b b†` takes the value `-(n + 1)` on some state. The energy can be made as low
as one likes. This breaks the energy bound, so a field of spin 1/2 cannot obey the rule of bosons.

Here `bd` stands for `b†`. The proof uses only the rule itself, so nothing else about `bd`
is assumed. Such a pair needs infinitely many levels, since
`Uncertainty.no_canonical_pair_of_matrices` rules out finitely many. `boson_mode_exists`
gives one. -/
theorem commutator_energy_has_no_floor {E : Type*} [AddCommGroup E] [Module ℂ E]
    (b bd : E →ₗ[ℂ] E) (hcomm : ∀ v, b (bd v) - bd (b v) = v)
    (vac : E) (hvac : b vac = 0) (hne : vac ≠ 0) (n : ℕ) :
    ∃ w : E, w ≠ 0 ∧ -(b (bd w)) = (-((n : ℂ) + 1)) • w := by
  have key : ∀ k : ℕ, bd^[k] vac ≠ 0 ∧ bd (b (bd^[k] vac)) = (k : ℂ) • bd^[k] vac := by
    intro k
    induction k with
    | zero => exact ⟨hne, by simp [hvac]⟩
    | succ k ih =>
      obtain ⟨hk, hN⟩ := ih
      have hw : bd^[k + 1] vac = bd (bd^[k] vac) := Function.iterate_succ_apply' _ _ _
      have hstep : b (bd (bd^[k] vac)) = ((k : ℂ) + 1) • bd^[k] vac := by
        have h := hcomm (bd^[k] vac)
        rw [hN, sub_eq_iff_eq_add] at h
        rw [h]
        module
      rw [hw]
      refine ⟨?_, ?_⟩
      · intro h0
        rw [h0, map_zero] at hstep
        have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
        rcases smul_eq_zero.mp hstep.symm with h | h
        · exact hk1 h
        · exact hk h
      · rw [hstep, map_smul]
        push_cast
        rfl
  obtain ⟨hw, hN⟩ := key n
  refine ⟨bd^[n] vac, hw, ?_⟩
  have h := hcomm (bd^[n] vac)
  rw [hN, sub_eq_iff_eq_add] at h
  rw [h]
  module

/-- The rule of bosons can be met. Take polynomials in one variable. Let `b` be the
derivative, let `b†` be multiplication by the variable, and let the empty state be the
constant `1`. This is the harmonic oscillator. -/
theorem boson_mode_exists :
    ∃ (b bd : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (vac : Polynomial ℂ),
      (∀ v, b (bd v) - bd (b v) = v) ∧ b vac = 0 ∧ vac ≠ 0 := by
  refine ⟨Polynomial.derivative, LinearMap.mulLeft ℂ Polynomial.X, 1, ?_, ?_, one_ne_zero⟩
  · intro v
    simp [Polynomial.derivative_mul]
  · simp

/-! ## The energy of one mode, as a definition

The theorems above are about `a† a - b b†`. The physics behind them is that one mode of a
free field of spin 1/2 with frequency `ω` has the energy `ω (a† a - b b†)`: the particle part
counts quanta with a plus sign, and the antiparticle part comes with `- b b†`, in the order
in which the field's expansion produces it. This form is taken from quantum field theory
(W. Pauli, Phys. Rev. 58 (1940) 716; S. Weinberg, The Quantum Theory of Fields, Volume I,
sections 5.2 and 7.5). It is an input of the argument, not a consequence of the energy bound. The
definitions below name it, so that both halves of the argument use the same energy. -/

/-- **The energy of one mode of a spin 1/2 field**, `ω (a† a - b b†)`, on finitely many
levels. `a` removes a particle and `b` removes an antiparticle. This form is taken as
given. -/
def modeEnergy {n : Type*} [Fintype n] [DecidableEq n] (ω : ℝ) (a b : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (ω : ℂ) • (aᴴ * a - b * bᴴ)

/-- **With the rule of fermions the mode energy has a floor.** If `ω ≥ 0` and
`b b† + b† b = 1`, then `modeEnergy ω a b + ω` is never negative: the energy is never below
`-ω`. -/
theorem modeEnergy_has_a_floor {n : Type*} [Fintype n] [DecidableEq n]
    (ω : ℝ) (hω : 0 ≤ ω) (a b : Matrix n n ℂ) (hb : b * bᴴ + bᴴ * b = 1) :
    (modeEnergy ω a b + (ω : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have h : modeEnergy ω a b + (ω : ℂ) • (1 : Matrix n n ℂ)
      = (ω : ℂ) • (aᴴ * a - b * bᴴ + 1) := by
    unfold modeEnergy
    rw [smul_add]
  rw [h]
  have hω' : (0 : ℂ) ≤ (ω : ℂ) := by exact_mod_cast hω
  exact (fermion_energy_has_a_floor a b hb).smul hω'

/-- **The energy of one mode, on any space of states.** The same `ω (a† a - b b†)`, with the
four operators `a`, `a†`, `b`, `b†` given as linear maps. Here `ad` stands for `a†` and `bd`
for `b†`. -/
def modeEnergyMap {E : Type*} [AddCommGroup E] [Module ℂ E] (ω : ℝ)
    (a ad b bd : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (ω : ℂ) • (ad ∘ₗ a - b ∘ₗ bd)

/-- **With the rule of bosons the mode energy has no floor.** Suppose `b b† - b† b = 1`, and
some state `vac ≠ 0` is empty of particles and of antiparticles. Suppose adding an
antiparticle does not disturb the particle count: `a` commutes with `b†`. Then for every
whole number `n` the mode energy has the value `-ω (n + 1)` on some state. -/
theorem modeEnergyMap_eigen_of_commutator {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ω : ℝ) (a ad b bd : E →ₗ[ℂ] E) (hcomm : ∀ v, b (bd v) - bd (b v) = v)
    (hab : ∀ v, a (bd v) = bd (a v))
    (vac : E) (ha : a vac = 0) (hvac : b vac = 0) (hne : vac ≠ 0) (n : ℕ) :
    ∃ w : E, w ≠ 0 ∧ modeEnergyMap ω a ad b bd w = (-(ω * ((n : ℝ) + 1)) : ℂ) • w := by
  have haw : ∀ k : ℕ, a (bd^[k] vac) = 0 := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [Function.iterate_succ_apply', hab, ih, map_zero]
  have key : ∀ k : ℕ, bd^[k] vac ≠ 0 ∧ bd (b (bd^[k] vac)) = (k : ℂ) • bd^[k] vac := by
    intro k
    induction k with
    | zero => exact ⟨hne, by simp [hvac]⟩
    | succ k ih =>
      obtain ⟨hk, hN⟩ := ih
      have hw : bd^[k + 1] vac = bd (bd^[k] vac) := Function.iterate_succ_apply' _ _ _
      have hstep : b (bd (bd^[k] vac)) = ((k : ℂ) + 1) • bd^[k] vac := by
        have h := hcomm (bd^[k] vac)
        rw [hN, sub_eq_iff_eq_add] at h
        rw [h]
        module
      rw [hw]
      refine ⟨?_, ?_⟩
      · intro h0
        rw [h0, map_zero] at hstep
        have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
        rcases smul_eq_zero.mp hstep.symm with h | h
        · exact hk1 h
        · exact hk h
      · rw [hstep, map_smul]
        push_cast
        rfl
  obtain ⟨hw, hN⟩ := key n
  refine ⟨bd^[n] vac, hw, ?_⟩
  have h := hcomm (bd^[n] vac)
  rw [hN, sub_eq_iff_eq_add] at h
  simp only [modeEnergyMap, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    haw n, map_zero, zero_sub, h]
  push_cast
  module

/-- **No floor, said directly.** With the rule of bosons and `ω > 0`, the mode energy has
eigenvalues below every bound. This breaks the energy bound. -/
theorem modeEnergyMap_no_floor {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ω : ℝ) (hω : 0 < ω) (a ad b bd : E →ₗ[ℂ] E) (hcomm : ∀ v, b (bd v) - bd (b v) = v)
    (hab : ∀ v, a (bd v) = bd (a v))
    (vac : E) (ha : a vac = 0) (hvac : b vac = 0) (hne : vac ≠ 0) (c : ℝ) :
    ∃ (w : E) (e : ℝ), w ≠ 0 ∧ e < c ∧ modeEnergyMap ω a ad b bd w = (e : ℂ) • w := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-c / ω)
  obtain ⟨w, hw, he⟩ := modeEnergyMap_eigen_of_commutator ω a ad b bd hcomm hab vac ha hvac
    hne n
  refine ⟨w, -(ω * ((n : ℝ) + 1)), hw, ?_, by rw [he]; push_cast; rfl⟩
  have h1 : -c < ω * n := by rwa [div_lt_iff₀ hω, mul_comm] at hn
  nlinarith

/-- The assumptions of `modeEnergyMap_no_floor` can all be met: take the harmonic oscillator
of `boson_mode_exists` for the antiparticle and `a = a† = 0`. -/
theorem modeEnergyMap_no_floor_assumptions_hold :
    ∃ (a b bd : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) (vac : Polynomial ℂ),
      (∀ v, b (bd v) - bd (b v) = v) ∧ (∀ v, a (bd v) = bd (a v)) ∧
        a vac = 0 ∧ b vac = 0 ∧ vac ≠ 0 := by
  obtain ⟨b, bd, vac, h1, h2, h3⟩ := boson_mode_exists
  exact ⟨0, b, bd, vac, h1, fun v => by simp, by simp, h2, h3⟩

end

end FromAxioms.SpinStatistics
