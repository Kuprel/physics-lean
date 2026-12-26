import math.OneParticle

/-!
# The same current algebra for the two particle statistics

The polynomial and exterior-algebra representations have different exchange
laws. Their number-preserving bilinears have the same ordinary commutators.
The single-excitation subspace detects every matrix element, including
off-diagonal transitions.
-/

namespace Theory.OneParticle.Modes
noncomputable section
open QuantumField Matrix

variable {M V : Type*} [DecidableEq M] [AddCommGroup V] [Module ℂ V]

/-- A particle is removed at `j` and created at `i`. -/
def move (D : Modes M V) (i j : M) := D.create i * D.remove j

/-- The bilinears act by the defining representation and its dual. -/
structure CurrentLaw (D : Modes M V) : Prop where
  create (i j k : M) : D.move i j * D.create k - D.create k * D.move i j =
    if j = k then D.create i else 0
  remove (i j k : M) : D.move i j * D.remove k - D.remove k * D.move i j =
    if i = k then -D.remove j else 0

private theorem bracket {R : Type*} [Ring R] (a b c : R) :
    a*b*c - c*(a*b) = a*(b*c-c*b) + (a*c-c*a)*b := by noncomm_ring

private theorem graded {R : Type*} [Ring R] (a b c : R) :
    a*b*c - c*(a*b) = a*(b*c+c*b) - (c*a+a*c)*b := by noncomm_ring

theorem boson_current (M : Type*) [DecidableEq M] : (boson M).CurrentLaw := by
  constructor
  · intro i j k
    simp only [move, boson, bracket, fock_commutator, fockRaise_comm i k, sub_self]
    split <;> simp
  · intro i j k
    simp only [move, boson, bracket, fockLower_comm j k, sub_self]
    rw [← neg_sub (fockLower k * fockRaise i), fock_commutator]
    split_ifs with h h <;> simp_all [eq_comm]
    exact neg_one_mul (fockLower j)

theorem fermion_current (M : Type*) [DecidableEq M] : (fermion M).CurrentLaw := by
  constructor
  · intro i j k
    unfold move fermion
    dsimp only
    rw [graded, fermi_mixed, fermiRaise_anticomm]
    split <;> simp
  · intro i j k
    unfold move fermion
    dsimp only
    rw [graded, fermi_mixed, fermiLower_anticomm]
    split_ifs with h h <;> simp_all [eq_comm]

variable {D : Modes M V}

/-- This is the ordinary matrix-unit Lie bracket, also for fermions. -/
theorem CurrentLaw.moves (h : D.CurrentLaw) (i j k l : M) :
    D.move i j * D.move k l - D.move k l * D.move i j =
      (if j = k then D.move i l else 0) - (if i = l then D.move k j else 0) := by
  calc
    _ = (D.move i j * D.create k - D.create k * D.move i j) * D.remove l +
        D.create k * (D.move i j * D.remove l - D.remove l * D.move i j) := by
      unfold move
      noncomm_ring
    _ = _ := by rw [h.create, h.remove]; split_ifs <;> simp [move, sub_eq_add_neg]

/-- Measurements on disjoint modes commute even for the exterior algebra. -/
theorem CurrentLaw.locality (h : D.CurrentLaw) (i j k l : M) (hjk : j ≠ k) (hil : i ≠ l) :
    Commute (D.move i j) (D.move k l) := by
  exact sub_eq_zero.mp (by rw [h.moves, ite_eq_right hjk, ite_eq_right hil, sub_zero])

variable [Fintype M] (D)

def lift : Matrix M M ℂ →ₗ[ℂ] Module.End ℂ V where
  toFun A := ∑ i, ∑ j, A i j • D.move i j
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z A := by simp [Finset.smul_sum, smul_smul]

theorem lift_apply (A : Matrix M M ℂ) (v : M → ℂ) :
    D.lift A (D.one v) = D.one (A *ᵥ v) := by
  change (∑ i, ∑ j, A i j • D.move i j : Module.End ℂ V) (D.one v) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, move, mul_apply_eq_comp,
    lower, map_smul, smul_smul]
  simp only [one, LinearMap.coe_mk, AddHom.coe_mk, mulVec,
    dotProduct, Finset.sum_smul]

theorem lift_faithful : Function.Injective D.lift := by
  intro A B h
  ext i j
  have := D.faithful (show D.one (A *ᵥ Pi.single j 1) = D.one (B *ᵥ Pi.single j 1) by
    rw [← lift_apply, ← lift_apply, h])
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun this i

theorem diagonal_energy (ω : M → ℝ) :
    D.lift (diagonal fun i => (ω i : ℂ)) = D.hamiltonian ω := by
  simp [lift, diagonal_apply, move, hamiltonian, fermiEnergy]

variable {D}

theorem CurrentLaw.lift_move (h : D.CurrentLaw) (A : Matrix M M ℂ) (k l : M) :
    commWith (D.move k l) (D.lift A) =
    (∑ i, A i k • D.move i l) - ∑ j, A l j • D.move k j := by
  change commWith _ (∑ i, ∑ j, A i j • D.move i j) = _
  simp only [map_sum, map_smul, commWith_apply, h.moves, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp [apply_ite]
  · rw [Finset.sum_comm]
    simp [apply_ite]

/-- The lift preserves Lie brackets on the entire many-particle space.
No occupation cutoff is needed, even for bosons. -/
theorem CurrentLaw.lift_bracket (h : D.CurrentLaw) (A B : Matrix M M ℂ) :
    D.lift A * D.lift B - D.lift B * D.lift A = D.lift (A * B - B * A) := by
  have step (k l) : commWith (D.lift A) (D.move k l) =
      (∑ j, A l j • D.move k j) - ∑ i, A i k • D.move i l := by
    rw [commWith_apply, ← neg_sub, ← commWith_apply, h.lift_move, neg_sub]
  rw [← commWith_apply, map_sub]
  have flip (X Y : Module.End ℂ V) : commWith Y X = -commWith X Y := by
    rw [commWith_apply, commWith_apply, neg_sub]
  rw [flip, show D.lift B = ∑ k, ∑ l, B k l • D.move k l from rfl]
  simp only [map_sum, map_smul, step, smul_sub, Finset.sum_sub_distrib, neg_sub,
    Finset.smul_sum, smul_smul]
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_smul]
  congr 1
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

end
end Theory.OneParticle.Modes
