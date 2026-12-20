import math.FermiDeterminant

/-!
# Trace raising and lowering on fermionic determinants

Multiplication by a power sum raises each occupied orbital in turn.
Its Fock adjoint lowers the same orbitals with falling factorial
weights. These identities hold also for an unsorted list of levels.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset CompletedFock QuantumField

variable {n : ℕ}

def down (n k : ℕ) : Module.End ℂ (Poly (Fin n)) := ∑ i : Fin n, jets i k

theorem down_apply (k : ℕ) (f : Poly (Fin n)) : down n k f = ∑ i, jets i k f := by
  simp [down,LinearMap.sum_apply]

theorem powers_adjoint (i : Fin n) (k : ℕ) (f g : Poly (Fin n)) :
    inner ℂ (embed (X i ^ k * f)) (embed g) = inner ℂ (embed f) (embed (jets i k g)) := by
  induction k generalizing g with
  | zero => simp [jets]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have e : jets i (k+1) g = jets i k (fockLower i g) := by
      rw [jets,pow_succ,Module.End.mul_apply]; rfl
    rw [← fockRaise_apply,ladder_adjoint,ih,e]

def power (n k : ℕ) : Poly (Fin n) := ∑ i, X i ^ k

theorem adjoint (k : ℕ) (f g : Poly (Fin n)) :
    inner ℂ (embed (power n k * f)) (embed g) = inner ℂ (embed f) (embed (down n k g)) := by
  simp only [power, sum_mul, down_apply, map_sum, sum_inner, inner_sum, powers_adjoint]

def product (s : Levels n) (σ : Equiv.Perm (Fin n)) : Poly (Fin n) :=
  ∏ j, X (σ j) ^ s j

theorem expansion (s : Levels n) :
    det s = ∑ σ : Equiv.Perm (Fin n), σ.sign • product s σ := by
  simp only [det, Matrix.det_apply, product, table_apply]

theorem factor (s : Levels n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    product s σ = X (σ j)^s j * ∏ i ∈ univ.erase j, X (σ i)^s i :=
  (mul_prod_erase _ (fun i => X (σ i)^s i) (mem_univ j)).symm

theorem change_one (s : Levels n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (m : ℕ) :
    product (Function.update s j m) σ =
      X (σ j)^m * ∏ i ∈ univ.erase j, X (σ i)^s i := by
  rw [factor _ σ j, Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])

theorem constant_rest (s : Levels n) (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (t : Finset (Fin n)) (h : j ∉ t) :
    pderiv (σ j) (∏ i ∈ t, X (σ i) ^ s i : Poly (Fin n)) = 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [mem_insert,not_or] at h
    rw [prod_insert ha,pderiv_mul,ih h.2,pderiv_pow,
      pderiv_X_of_ne (σ.injective.ne (Ne.symm h.1))]
    simp

def lower (s : Levels n) (j : Fin n) (k : ℕ) : Levels n := Function.update s j (s j - k)

theorem down_product (s : Levels n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    down n k (product s σ) =
      ∑ j, ((s j).descFactorial k : ℂ) • product (lower s j k) σ := by
  rw [down_apply,← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro j _
  rw [factor s σ j, jets_power _ _ _ (constant_rest s σ j _ (notMem_erase _ _)),lower,
    change_one,MvPolynomial.smul_eq_C_mul,map_natCast]

theorem down_det (s : Levels n) (k : ℕ) :
    down n k (det s) = ∑ j, ((s j).descFactorial k : ℂ) • det (lower s j k) := by
  simp only [expansion,map_sum,Units.smul_def,map_zsmul,down_product,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem raise_product (s : Levels n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    power n k * product s σ = ∑ j, product (Function.update s j (s j+k)) σ := by
  rw [power,sum_mul,← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro j _
  rw [factor s σ j, change_one,pow_add]
  ring

theorem raise_det (s : Levels n) (k : ℕ) :
    power n k * det s = ∑ j, det (Function.update s j (s j+k)) := by
  simp only [expansion,Finset.mul_sum,Units.smul_def,mul_smul_comm,raise_product,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem raise_sea (n k : ℕ) : power n k * sea n = ∑ j : Fin n, excited k j := by
  rw [← ground_det,raise_det]
  rfl

end
end Theory.MatrixOscillator.Slater
