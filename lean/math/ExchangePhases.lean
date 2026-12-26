import Mathlib
import math.Irreducible

/-!
# Scalar exchange phases

One-dimensional unitary representations take values in the complex
unit circle. For permutations the only possibilities are the trivial
character and the sign. For the Artin presentation of braids, one
arbitrary common phase determines the entire character.

These are statements about the two groups. Identifying them with the
fundamental groups of unordered configurations is a separate step.
-/

namespace Theory.ExchangePhases

open Equiv
noncomputable section

section Permutations
variable {X : Type*} [Fintype X] [DecidableEq X]

private def signs : ℤˣ →* Circle where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl|rfl <;>
      rcases Int.units_eq_one_or y with rfl|rfl <;> simp

/-- The unitary character that changes sign on odd permutations. -/
def parity (X : Type*) [Fintype X] [DecidableEq X] : Perm X →* Circle :=
  signs.comp Perm.sign

theorem parity_swap {i j : X} (h : i ≠ j) : parity X (swap i j) = -1 := by
  rw [parity, MonoidHom.comp_apply, Perm.sign_swap h]
  simp [signs]

omit [Fintype X] in
theorem swap_phase (χ : Perm X →* Circle) (i j : X) :
    χ (swap i j) = 1 ∨ χ (swap i j) = -1 := by
  have h : (χ (swap i j) : ℂ) * (χ (swap i j) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← map_mul, swap_mul_self, map_one, Circle.coe_one]
  rcases mul_self_eq_one_iff.mp h with hp|hn
  · left
    exact Circle.ext (hp.trans Circle.coe_one.symm)
  · right
    exact Circle.ext (by rw [hn, Circle.coe_neg, Circle.coe_one])

omit [Fintype X] in
theorem same_swap_phase (χ : Perm X →* Circle) {i j k l : X} (h : i ≠ j) (g : k ≠ l) :
    χ (swap i j) = χ (swap k l) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (Perm.isConj_swap h g)
  rw [← hu, map_mul, map_mul, map_inv, mul_comm (χ u), mul_assoc, mul_inv_cancel, mul_one]

private theorem determined_by_swap {i j : X} (h : i ≠ j) {χ ψ : Perm X →* Circle}
    (he : χ (swap i j) = ψ (swap i j)) : χ = ψ := by
  apply MonoidHom.ext
  intro σ
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hn ih =>
    rw [map_mul, map_mul, ih, same_swap_phase χ hn h, he, same_swap_phase ψ hn h]

/-- With two or more particles every unitary character is trivial or parity. -/
theorem permutation_characters (χ : Perm X →* Circle) {i j : X} (h : i ≠ j) :
    χ = 1 ∨ χ = parity X := by
  rcases swap_phase χ i j with he|he
  · exact Or.inl (determined_by_swap h (by simpa using he))
  · exact Or.inr (determined_by_swap h (he.trans (parity_swap h).symm))

theorem parity_ne_one {i j : X} (h : i ≠ j) : parity X ≠ 1 := by
  intro he
  have hs := parity_swap h
  rw [he, MonoidHom.one_apply] at hs
  have hz := congrArg (fun x : Circle => (x : ℂ)) hs
  norm_num at hz

end Permutations

section Braids

/-- Artin relations on n generators, for n + 1 strands. Adjacent
generators satisfy the braid relation and distant ones commute. -/
def relations (n : ℕ) : Set (FreeGroup (Fin n)) :=
  let b := FreeGroup.of (α := Fin n)
  {w | ∃ i j : Fin n,
    (i.val + 1 = j.val ∧ w = b i * b j * b i * (b j * b i * b j)⁻¹) ∨
    (i.val + 1 < j.val ∧ w = b i * b j * (b j * b i)⁻¹)}

abbrev Braid (strands : ℕ) := PresentedGroup (relations (strands - 1))

variable {n : ℕ}

/-- The elementary positive crossings, numbered from zero. -/
def crossing (i : Fin n) : Braid (n + 1) := PresentedGroup.of i

theorem braid_relation {i j : Fin n} (h : i.val + 1 = j.val) :
    crossing i * crossing j * crossing i = crossing j * crossing i * crossing j := by
  let b := FreeGroup.of (α := Fin n)
  have hm : b i * b j * b i * (b j * b i * b j)⁻¹ ∈ relations n :=
    ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  have e := PresentedGroup.one_of_mem hm
  simp only [map_mul, map_inv, mul_inv_eq_one] at e
  exact e

/-- Every unit phase extends to a braid character. -/
def braidPhase (n : ℕ) (z : Circle) : Braid (n + 1) →* Circle :=
  PresentedGroup.toGroup (f := fun _ : Fin n => z) (rels := relations n) (by
    rintro _ ⟨i, j, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ <;> simp)

theorem braidPhase_crossing (z : Circle) (i : Fin n) :
    braidPhase n z (crossing i) = z := PresentedGroup.toGroup.of _

/-- Commutativity of phases lets us cancel one crossing of each kind
in the braid relation. -/
theorem adjacent (χ : Braid (n + 1) →* Circle) {i j : Fin n} (h : i.val + 1 = j.val) :
    χ (crossing i) = χ (crossing j) := by
  have e := congrArg χ (braid_relation h)
  simp only [map_mul] at e
  rw [mul_comm (χ (crossing j)) (χ (crossing i))] at e
  exact mul_left_cancel e

theorem common_phase (χ : Braid (n + 2) →* Circle) (i : Fin (n + 1)) :
    χ (crossing i) = χ (crossing (0 : Fin (n + 1))) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (adjacent χ (i := i.castSucc) (j := i.succ) rfl).symm.trans ih

/-- For at least two strands, evaluation at one positive crossing is
a bijection from all one-dimensional unitary representations to phases. -/
def braidCharacters (n : ℕ) : (Braid (n + 2) →* Circle) ≃ Circle where
  toFun χ := χ (crossing (0 : Fin (n + 1)))
  invFun z := braidPhase (n + 1) z
  left_inv χ := by
    apply PresentedGroup.ext
    intro i
    exact (braidPhase_crossing _ i).trans (common_phase χ i).symm
  right_inv z := braidPhase_crossing z (0 : Fin (n + 1))

theorem braid_character_iff (χ : Braid (n + 2) →* Circle) (z : Circle) :
    χ = braidPhase (n + 1) z ↔ ∀ i : Fin (n + 1), χ (crossing i) = z := by
  constructor
  · rintro rfl i
    exact braidPhase_crossing _ _
  · intro h
    exact (braidCharacters n).injective ((h 0).trans (braidPhase_crossing z (0 : Fin (n+1))).symm)

end Braids

end
end Theory.ExchangePhases
