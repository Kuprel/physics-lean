import Mathlib
import math.Irreducible

/-!
# Step 8: identical particles

The page's Step 8 says that identical particles come in two kinds. Swapping two bosons
leaves the amplitude alone. Swapping two fermions flips its sign, and so two fermions
can never be found in the same state (the exclusion principle).

This file proves the algebra behind those sentences.

* `exchange_sign`: a swap done twice is no change, so a state that the swap only rescales
  is rescaled by `+1` or by `-1`. There is no third option. (The swap itself is not `±1`:
  on a pair of distinct states it mixes them. The claim is about the number that
  multiplies a state the swap only rescales.)
* `symmetric_antisymmetric`: every state splits in exactly one way into a part that the swap
  keeps and a part whose sign the swap flips.
* `pauli_exclusion`, `pauli_exclusion_many`: an amplitude that flips sign under a swap
  vanishes whenever two particles carry the same label.
* `slater_antisymmetric`, `slater_eq_zero_of_same_state`, `slater_eq_zero_of_same_place`:
  the determinant built from single-particle wavefunctions is such an amplitude, and it is
  zero when two particles are put into one state.
* `bosons_can_share`, `bosons_can_share_many`: the symmetric product has no such
  restriction, for two particles and for any number `N`.

What is *not* proved here: that the sign is `+1` for whole-number spin and `-1` for
half-odd spin (the spin-statistics theorem), and that antiparticles must exist. Those need
quantum field theory, which is not in Mathlib.
-/

namespace Theory.Exchange

/-! ## The swap has only two signs -/

section Swap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Swapping twice changes nothing, written pointwise. -/
private theorem swap_swap (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = LinearMap.id) (v : V) :
    P (P v) = v := by
  have h := congrArg (fun f : V →ₗ[ℂ] V => f v) hP
  simpa using h

/-- Bosons or fermions, nothing else. Let `P` swap two identical particles, so that doing it
twice changes nothing. If a state `ψ` is only multiplied by a number `c` when the particles
are swapped, then `c` is `+1` or `-1`. -/
theorem exchange_sign (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = LinearMap.id) (ψ : V) (hψ : ψ ≠ 0)
    (c : ℂ) (h : P ψ = c • ψ) : c = 1 ∨ c = -1 := by
  have h2 : P (P ψ) = ψ := swap_swap P hP ψ
  rw [h, map_smul, h, smul_smul] at h2
  have h3 : (c * c - 1) • ψ = 0 := by
    rw [sub_smul, h2, one_smul, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : (c - 1) * (c + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · left
      linear_combination h6
    · right
      linear_combination h6
  · exact absurd h4 hψ

/-- Every state of two identical particles is, in exactly one way, a sum of a part that the
swap leaves alone (the boson part) and a part whose sign the swap flips (the fermion part). -/
theorem symmetric_antisymmetric (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = LinearMap.id) (ψ : V) :
    ∃! q : V × V, P q.1 = q.1 ∧ P q.2 = -q.2 ∧ ψ = q.1 + q.2 := by
  have hPP : ∀ v, P (P v) = v := swap_swap P hP
  refine ⟨((1 / 2 : ℂ) • (ψ + P ψ), (1 / 2 : ℂ) • (ψ - P ψ)), ⟨?_, ?_, ?_⟩, ?_⟩
  · show P ((1 / 2 : ℂ) • (ψ + P ψ)) = (1 / 2 : ℂ) • (ψ + P ψ)
    rw [map_smul, map_add, hPP, add_comm]
  · show P ((1 / 2 : ℂ) • (ψ - P ψ)) = -((1 / 2 : ℂ) • (ψ - P ψ))
    rw [map_smul, map_sub, hPP]
    module
  · show ψ = (1 / 2 : ℂ) • (ψ + P ψ) + (1 / 2 : ℂ) • (ψ - P ψ)
    module
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    have ha' : P a = a := ha
    have hb' : P b = -b := hb
    have hab' : ψ = a + b := hab
    have hPψ : P ψ = a - b := by
      rw [hab', map_add, ha', hb']
      abel
    refine Prod.ext ?_ ?_
    · show a = (1 / 2 : ℂ) • (ψ + P ψ)
      rw [hPψ, hab']
      module
    · show b = (1 / 2 : ℂ) • (ψ - P ψ)
      rw [hPψ, hab']
      module

end Swap

/-! ## The exclusion principle -/

/-- The exclusion principle for two particles. If the amplitude flips sign when the two
particles are swapped, then the amplitude for both to carry the same label is zero. -/
theorem pauli_exclusion {α : Type*} (ψ : α → α → ℂ) (h : ∀ a b, ψ a b = -ψ b a) :
    ∀ a, ψ a a = 0 := by
  intro a
  have h1 := h a a
  linear_combination (1 / 2 : ℂ) * h1

/-- The exclusion principle for `N` particles. Here `x i` is the label (place, spin, state)
of particle `i`. If the amplitude flips sign whenever two particles are swapped, it is zero
for every arrangement in which two particles carry the same label. -/
theorem pauli_exclusion_many {α : Type*} {N : ℕ} (ψ : (Fin N → α) → ℂ)
    (h : ∀ (x : Fin N → α) (i j : Fin N), i ≠ j → ψ (x ∘ Equiv.swap i j) = -ψ x)
    (x : Fin N → α) (i j : Fin N) (hij : i ≠ j) (hx : x i = x j) : ψ x = 0 := by
  have h1 := h x i j hij
  have h2 : x ∘ Equiv.swap i j = x := by
    funext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left]
      exact hx.symm
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        exact hx
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [h2] at h1
  linear_combination (1 / 2 : ℂ) * h1

/-! ## The standard fermion amplitude: a determinant -/

/-- The amplitude for `N` fermions built from `N` single-particle wavefunctions `φ i`:
the determinant of the table whose entry in row `i` and column `j` is `φ i (x j)`.
(The usual factor `1 / √(N!)` is left out. It does not affect any statement below.) -/
noncomputable def slater {α : Type*} {N : ℕ} (φ : Fin N → α → ℂ) (x : Fin N → α) : ℂ :=
  Matrix.det (Matrix.of fun i j => φ i (x j))

/-- Swapping two particles flips the sign of the determinant amplitude. -/
theorem slater_antisymmetric {α : Type*} {N : ℕ} (φ : Fin N → α → ℂ) (x : Fin N → α)
    (i j : Fin N) (hij : i ≠ j) :
    slater φ (x ∘ Equiv.swap i j) = -slater φ x := by
  unfold slater
  have h : (Matrix.of fun a b => φ a ((x ∘ Equiv.swap i j) b))
      = (Matrix.of fun a b => φ a (x b)).submatrix id (Equiv.swap i j) := by
    ext a b
    simp [Matrix.submatrix_apply]
  rw [h, Matrix.det_permute', Equiv.Perm.sign_swap hij]
  simp

/-- Two fermions cannot occupy one state. If two of the single-particle wavefunctions are
the same, the determinant amplitude is zero for every arrangement of the particles. -/
theorem slater_eq_zero_of_same_state {α : Type*} {N : ℕ} (φ : Fin N → α → ℂ)
    (i j : Fin N) (hij : i ≠ j) (h : φ i = φ j) (x : Fin N → α) : slater φ x = 0 := by
  unfold slater
  apply Matrix.det_zero_of_row_eq hij
  funext b
  simp [h]

/-- Two fermions cannot be found with the same label. If two particles sit at the same
value of `x`, the determinant amplitude is zero. This is `pauli_exclusion_many` applied to
the determinant. -/
theorem slater_eq_zero_of_same_place {α : Type*} {N : ℕ} (φ : Fin N → α → ℂ)
    (x : Fin N → α) (i j : Fin N) (hij : i ≠ j) (hx : x i = x j) : slater φ x = 0 :=
  pauli_exclusion_many (slater φ) (fun y a b hab => slater_antisymmetric φ y a b hab) x i j hij hx

/-! ## Bosons have no such restriction -/

/-- Bosons can share. Put two particles into the same single-particle wavefunction `φ`.
The product amplitude does not change when the particles are swapped. And wherever `φ` is
not zero, the amplitude for finding both particles there is not zero either. Compare
`pauli_exclusion`, where that amplitude is always zero. -/
theorem bosons_can_share {α : Type*} (φ : α → ℂ) :
    (∀ a b, φ a * φ b = φ b * φ a) ∧
      (∀ a, φ a ≠ 0 → φ a * φ a ≠ 0) ∧
      ((∃ a, φ a ≠ 0) → ∃ a b, φ a * φ b ≠ 0) := by
  refine ⟨fun a b => mul_comm _ _, fun a ha => mul_ne_zero ha ha, ?_⟩
  rintro ⟨a, ha⟩
  exact ⟨a, a, mul_ne_zero ha ha⟩

/-- **Any number of bosons can share one state.** Put `N` particles into the same
single-particle wavefunction `φ`, with amplitude `∏ i, φ (x i)`. The amplitude does not
change under any rearrangement of the particles, so in particular under every swap. And
wherever `φ` is not zero, the amplitude for finding all `N` particles at that one place is
not zero either. Compare `pauli_exclusion_many`, where that amplitude is always zero. -/
theorem bosons_can_share_many {α : Type*} {N : ℕ} (φ : α → ℂ) :
    (∀ (x : Fin N → α) (σ : Equiv.Perm (Fin N)), ∏ i, φ ((x ∘ σ) i) = ∏ i, φ (x i)) ∧
      ∀ a, φ a ≠ 0 → ∏ _i : Fin N, φ a ≠ 0 := by
  refine ⟨fun x σ => ?_, fun a ha => ?_⟩
  · exact Equiv.prod_comp σ (fun i => φ (x i))
  · rw [Finset.prod_const]
    exact pow_ne_zero _ ha

end Theory.Exchange
