import FromAxioms.VacuumExponential
import FromAxioms.LatticeSquareRoot

/-!
# Canonical lattice observables with explicit ℏ

In oscillator units q and p both scale by √ℏ. The creation coefficient
of momentum is purely imaginary. This fixes the ordering of the mixed
vacuum covariance.
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock Matrix
open scoped MatrixOrder

variable {M : Type*} [Fintype M]
variable (O : Matrix M M ℝ) (ω : M → ℝ)
variable (ℏ : ℝ)

def Q (x : M) := (Real.sqrt ℏ : ℂ) • siteQ O ω x
def P (x : M) := (Real.sqrt ℏ : ℂ) • siteP O ω x

def qProfile (x k : M) : ℂ :=
  (Real.sqrt ℏ : ℂ) * O x k * (Real.sqrt (2 * ω k) : ℂ)⁻¹

def pProfile (x k : M) : ℂ :=
  (Real.sqrt ℏ : ℂ) * O x k * (Real.sqrt (ω k / 2) : ℂ) * Complex.I

theorem q_field (x : M) : Q O ω ℏ x = phi (qProfile O ω ℏ x) := by
  simp only [Q,siteQ,normal,transpose_apply,phi,up,down,qProfile,fockQ,
    Finset.smul_sum,smul_add,Finset.sum_add_distrib,smul_smul,map_mul,map_inv₀,Complex.conj_ofReal]
  rw [add_comm]
  simp only [mul_assoc]

theorem p_field (x : M) : P O ω ℏ x = phi (pProfile O ω ℏ x) := by
  simp only [P,siteP,normal,transpose_apply,phi,up,down,pProfile,fockP_eq,
    Finset.smul_sum,smul_add,Finset.sum_add_distrib,smul_smul,map_mul,Complex.conj_ofReal,
    Complex.conj_I]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> congr 1 <;> ring

def fieldMap : (M → ℂ) →ₗ[ℝ] Module.End ℂ (Fock M) where
  toFun := phi
  map_add' a b := by
    simp only [phi,up,down,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [phi,up,down,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,
      mul_smul,smul_add,Finset.smul_sum,RingHom.id_apply]
    simp only [Complex.coe_smul]

def linearProfile (r s : M → ℝ) :=
  ∑ x, (r x • qProfile O ω ℏ x + s x • pProfile O ω ℏ x)

theorem observable_eq (r s : M → ℝ) :
    (∑ x, (r x • Q O ω ℏ x + s x • P O ω ℏ x)) = phi (linearProfile O ω ℏ r s) := by
  change _ = fieldMap _
  simp only [linearProfile,map_sum,map_add,map_smul,q_field,p_field]
  rfl


theorem physical_hamiltonian [DecidableEq M] (hh : 0 ≤ ℏ) (K : Matrix M M ℝ)
    (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1) (hw : ∀ k, 0 < ω k)
    (hk : K = O * diagonal (fun k => ω k ^ 2) * Oᵀ) :
    hamiltonian K (Q O ω ℏ) (P O ω ℏ) =
      (ℏ : ℂ) • modeEnergy ω fockLower fockRaise := by
  rw [← site_hamiltonian K O hO hO' ω hw hk]
  have he : (Real.sqrt ℏ : ℂ) * Real.sqrt ℏ = ℏ := by
    exact_mod_cast Real.mul_self_sqrt hh
  simp only [hamiltonian,Q,P,smul_mul_assoc,mul_smul_comm,smul_smul,he]
  rw [smul_add]
  simp only [Finset.smul_sum,smul_smul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring


end
end FromAxioms.FreeField
