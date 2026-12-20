import math.DropletFock
import Mathlib.Tactic.NoncommRing

/-!
# An oscillator realization of the affine algebra

On an arbitrary finite number of independent oscillators choose
one displacement and the sum of quadratic generators. Keeping the
symmetric ordering fixes the vacuum energy at half the dimension.
-/
namespace Theory.Droplet.Affine.Oscillator
noncomputable section
set_option autoImplicit false
open QuantumField CompletedFock
open scoped InnerProductSpace

variable {M : Type*}

def create (M : Type*) [Fintype M] : Module.End ℂ (Fock M) :=
  ∑ i, fockRaise i * fockRaise i

def destroy (M : Type*) [Fintype M] : Module.End ℂ (Fock M) :=
  ∑ i, fockLower i * fockLower i

def symmetric (i : M) : Module.End ℂ (Fock M) :=
  fockRaise i * fockLower i + (1/2:ℂ) • (1 : Module.End ℂ (Fock M))

def hamiltonian (M : Type*) [Fintype M] : Module.End ℂ (Fock M) :=
  ∑ i : M, symmetric i

variable [Fintype M]

theorem ground :
    destroy M 1 = 0 := by
  simp [destroy,LinearMap.sum_apply,Module.End.mul_apply,fockLower_one]

theorem bottom :
    hamiltonian M 1 = ((Fintype.card M:ℂ) / 2) • (1 : Fock M) := by
  simp only [hamiltonian,LinearMap.sum_apply,symmetric,LinearMap.add_apply,
    Module.End.mul_apply,fockLower_one,map_zero,zero_add,LinearMap.smul_apply,
    Module.End.one_apply,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_one_div]

theorem adjoint (f g : Fock M) :
    ⟪embed (create M f),embed g⟫_ℂ = ⟪embed f,embed (destroy M g)⟫_ℂ := by
  simp only [create,destroy,LinearMap.sum_apply,map_sum,sum_inner,inner_sum,
    Module.End.mul_apply,ladder_adjoint]

theorem commute_square {R : Type*} [Ring R] (a b : R) :
    a * (b*b) - b*b*a = (a*b-b*a)*b + b*(a*b-b*a) := by noncomm_ring

theorem square_commute {R : Type*} [Ring R] (a b : R) :
    a*a*b - b*(a*a) = a*(a*b-b*a) + (a*b-b*a)*a := by noncomm_ring

variable [DecidableEq M]

omit [Fintype M] in
theorem single (i j : M) :
    fockLower i * (fockRaise j * fockRaise j) -
        fockRaise j * fockRaise j * fockLower i =
      if i = j then (2:ℂ) • fockRaise j else 0 := by
  rw [commute_square,fock_commutator]
  split <;> simp [two_smul]

theorem cross (i : M) :
    fockLower i * create M - create M * fockLower i = (2:ℂ) • fockRaise i := by
  rw [create,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [single,Finset.sum_ite_eq,Finset.mem_univ,if_true]

omit [Fintype M] in
theorem double (i j : M) :
    fockLower i * fockLower i * (fockRaise j * fockRaise j) -
        fockRaise j * fockRaise j * (fockLower i * fockLower i) =
      if i = j then (4:ℂ) • symmetric i else 0 := by
  rw [square_commute,single]
  split
  · next h =>
      subst j
      have e := fock_commutator i i
      rw [if_pos rfl] at e
      rw [symmetric,mul_smul_comm,smul_mul_assoc,sub_eq_iff_eq_add.mp e]
      module
  simp

theorem total :
    destroy M * create M - create M * destroy M = (4:ℂ) • hamiltonian M := by
  rw [destroy,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,hamiltonian,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [create,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [double,Finset.sum_ite_eq,Finset.mem_univ,if_true]

end
end Theory.Droplet.Affine.Oscillator
