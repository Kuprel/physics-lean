import math.RegisterWires
import math.ManyQubitGroup

/-!
# Generating the pair rotations with controlled flips

First obtain the two-site ZZ rotation by conjugating a one-site Z
rotation. Quarter turns on either wire give the other eight choices of
nonidentity Pauli axes. The identity axis keeps track of scalar phases.
-/
namespace Theory.RegisterCircuit
open Matrix ManyBitPauli Universal ManyQubitGroup TwoQubitGroup
open Complex (I)
noncomputable section

variable {m : ℕ} {i j : Fin m} {H : Submonoid (Register m)}

def rotation (a : Fin 4) (t : ℝ) : BitMat :=
  NormedSpace.exp ((t : ℂ) • (I • pauli4 a))

theorem rotation_unitary (a : Fin 4) (t : ℝ) : (rotation a t)ᴴ * rotation a t = 1 := by
  unfold rotation
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,conjTranspose_smul,pauli4_conjTranspose,
    show star I = -I from Complex.conj_I,Complex.star_def,Complex.conj_ofReal,
    neg_smul,smul_neg,← Matrix.exp_add_of_commute _ _
      (Commute.refl ((t : ℂ) • (I • pauli4 a))).neg_left,neg_add_cancel,NormedSpace.exp_zero]

theorem rotation_formula (a : Fin 4) (t : ℝ) :
    rotation a t = (Real.cos t : ℂ) • (1 : BitMat) + (Real.sin t : ℂ) • (I • pauli4 a) := by
  apply exp_involution (pauli4_conjTranspose a)
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b,rfl⟩
  · rw [pauli4_zero,one_mul]
  · rw [pauli4_succ,pauli_mul_self]

theorem phase (z : ℂ) (hz : ‖z‖ = 1) : rotation 0 z.arg = z • (1 : BitMat) := by
  have e := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul,Complex.exp_ofReal_mul_I] at e
  rw [rotation_formula,pauli4_zero,smul_smul,← add_smul,e]

theorem place_rotation (i : Fin m) (a : Fin 4) (t : ℝ) :
    place i (rotation a t) = NormedSpace.exp ((t : ℂ) • (I • pauliString (letter i a))) := by
  rw [rotation_formula,place_add,place_smul,place_one,place_smul,place_smul,
    exp_involution (string_hermitian _) (string_square _),string_letter]

def Spins (H : Submonoid (Register m)) (s : Labels m) : Prop :=
  ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • (I • pauliString s)) ∈ H

structure Generates (H : Submonoid (Register m)) : Prop where
  one : ∀ i a t, place i (rotation a t) ∈ H
  flip : ∀ i j, i ≠ j → cnot i j ∈ H

namespace Generates

theorem on_wire (h : Generates H) (i : Fin m) (a : Fin 4) : Spins H (letter i a) := by
  intro t
  rw [← place_rotation]
  exact h.one i a t

theorem parity (h : Generates H) (hij : i ≠ j) : Spins H (pair i j 3 3) := by
  have u : IsUnit (cnot i j) :=
    ⟨⟨_,_,cnot_square hij,cnot_square hij⟩,rfl⟩
  have v := inv_eq_right_inv (cnot_square hij)
  intro t
  have e : cnot i j * ((t : ℂ) • (I • pauliString (letter j 3))) * (cnot i j)⁻¹ =
      (t : ℂ) • (I • pauliString (pair i j 3 3)) := by
    rw [v,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      string_letter,string_pair hij]
    exact congrArg (fun M => (t : ℂ) • (I • M)) (cnot_z hij)
  rw [← e,Matrix.exp_conj _ _ u,v]
  exact mul_mem (mul_mem (h.flip i j hij) (h.on_wire j 3 _)) (h.flip i j hij)

theorem axis (h : Generates H) (hij : i ≠ j) (b : Fin 4) (hz : Spins H (pair i j 3 b))
    (a : Fin 4) (ha : a ≠ 0) : Spins H (pair i j a b) := by
  have step (p q r : Fin 4) (e : pauli4 p * pauli4 q = I • pauli4 r)
      (hq : Spins H (pair i j q b)) : Spins H (pair i j r b) := by
    have f : pauliString (letter i p) * pauliString (pair i j q b) =
        I • pauliString (pair i j r b) := by
      rw [string_letter,string_pair hij,string_pair hij,← Matrix.mul_assoc,place_mul,
        e,place_smul,Matrix.smul_mul]
    exact turn f (h.on_wire i p) hq
  have hx := step 2 3 1 σy_mul_σz hz
  fin_cases a
  · exact (ha rfl).elim
  · exact hx
  · exact step 3 1 2 σz_mul_σx hx
  · exact hz

theorem axes (h : Generates H) (hij : i ≠ j) (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) :
    Spins H (pair i j a b) := by
  apply h.axis hij b _ a ha
  have e : pair i j 3 b = pair j i b 3 := by
    funext k
    by_cases w : k = i
    · subst k
      simp [pair,hij]
    simp [pair,w]
  rw [e]
  exact h.axis (Ne.symm hij) 3 (h.parity (Ne.symm hij)) b hb

theorem pairs (h : Generates H) : PairSteps H := by
  intro s hs hc
  have hp : 0 < (sites s).card := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hs
    exact Finset.card_pos.mpr ⟨k,site_iff.mpr hk⟩
  rcases (show (sites s).card = 1 ∨ (sites s).card = 2 from by omega) with h1 | h2
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    have e : s = letter i (s i) := by
      funext k
      by_cases w : k = i
      · simp [letter,w]
      have z : s k = 0 := by
        by_contra hz
        have m := site_iff.mpr hz
        simp [hi,w] at m
      simp [letter,w,z]
    exact e.symm ▸ h.on_wire i (s i)
  · obtain ⟨i,j,hij,hp⟩ := Finset.card_eq_two.mp h2
    have hi : s i ≠ 0 := site_iff.mp (by simp [hp])
    have hj : s j ≠ 0 := site_iff.mp (by simp [hp])
    have e : s = pair i j (s i) (s j) := by
      funext k
      by_cases w : k = i
      · simp [pair,w]
      by_cases u : k = j
      · simp [pair,u,Ne.symm hij]
      have z : s k = 0 := by
        by_contra hz
        have m := site_iff.mpr hz
        simp [hp,w,u] at m
      simp [pair,w,u,z]
    exact e.symm ▸ h.axes hij (s i) (s j) hi hj

/-- Every phase is implemented on a single wire, giving exact equality
in U(2^m), including the scalar factor. -/
theorem all [NeZero m] (h : Generates H) {U : Register m} (hu : Uᴴ * U = 1) : U ∈ H := by
  obtain ⟨z,hz,V,hv,rfl⟩ := unitary_of_two_qubit h.pairs hu
  have hs := h.one 0 0 z.arg
  rw [phase z hz,place_smul,place_one] at hs
  simpa only [Matrix.smul_mul,Matrix.one_mul] using mul_mem hs hv

end Generates
end
end Theory.RegisterCircuit
