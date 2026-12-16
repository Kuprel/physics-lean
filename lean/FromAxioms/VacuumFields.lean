import FromAxioms.WickPairing
import FromAxioms.CompletedFock

/-!
# Smeared polynomial fields on finite sets of normal modes

Creation is linear in the complex mode profile, annihilation antilinear.
The polynomial vacuum is 1. All expectations use the factorial norm in
the Hilbert completion. We prove the pairing rule by commuting the first
annihilator through the remaining word.
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock

variable {M : Type*} [Fintype M]

def up (a : M → ℂ) := ∑ k, a k • fockRaise k
def down (a : M → ℂ) := ∑ k, conj (a k) • fockLower k
def phi (a : M → ℂ) := up a + down a
def cov (a b : M → ℂ) := ∑ k, conj (a k) * b k

theorem down_vac (a : M → ℂ) : down a 1 = 0 := by
  simp [down,LinearMap.sum_apply,fockLower_one]

theorem crossing (a b : M → ℂ) : down a * up b - up b * down a = cov a b • 1 := by
  classical
  erw [down,up,sum_smul_commutator (fun k => conj (a k)) b fockLower fockRaise]
  simp [fock_commutator,cov,Finset.sum_smul,smul_ite]

theorem down_comm (a b : M → ℂ) : down a * down b - down b * down a = 0 := by
  erw [down,down,sum_smul_commutator (fun k => conj (a k)) (fun k => conj (b k)) fockLower fockLower]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [fockLower_comm i j,sub_self,smul_zero]

theorem up_comm (a b : M → ℂ) : up a * up b - up b * up a = 0 := by
  erw [up,up,sum_smul_commutator a b fockRaise fockRaise]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [fockRaise_comm i j,sub_self,smul_zero]

theorem down_phi (a b : M → ℂ) :
    down a * phi b - phi b * down a = cov a b • 1 := by
  unfold phi
  rw [mul_add,add_mul,add_sub_add_comm,crossing,down_comm,add_zero]

theorem commutator (a b : M → ℂ) :
    phi a * phi b - phi b * phi a = (cov a b - cov b a) • 1 := by
  rw [show (cov a b - cov b a) • (1 : Module.End ℂ (Fock M)) = _ from
    sub_smul (cov a b) (cov b a) (1 : Module.End ℂ (Fock M)),← crossing,← crossing]
  have h := sub_eq_zero.mp (down_comm a b)
  have k := sub_eq_zero.mp (up_comm a b)
  simp only [phi,mul_add,add_mul,h,k]
  abel

theorem adjoint (a : M → ℂ) (f g : Fock M) :
    ⟪embed (up a f),embed g⟫_ℂ = ⟪embed f,embed (down a g)⟫_ℂ := by
  simp only [up,down,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    sum_inner,inner_smul_left,ladder_adjoint,inner_sum,inner_smul_right]

theorem symmetric (a : M → ℂ) (f g : Fock M) :
    ⟪embed (phi a f),embed g⟫_ℂ = ⟪embed f,embed (phi a g)⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (adjoint a g f)
  rw [inner_conj_symm,inner_conj_symm] at h
  simp only [phi,LinearMap.add_apply,map_add,inner_add_left,inner_add_right,adjoint]
  rw [h,add_comm]

theorem normalized : ⟪embed (1 : Fock M),embed 1⟫_ℂ = 1 := by
  simpa [weight] using against_monomial (1 : Fock M) 0 1


end
end FromAxioms.FreeField
