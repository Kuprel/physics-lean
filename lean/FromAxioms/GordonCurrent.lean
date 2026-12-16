import FromAxioms.QEDScattering

/-!
# Dirac and Pauli covariants

Write G(p) = −i slash(p) to give the massive Dirac equation eigenvalue
m. Its Clifford product uses the time-positive scalar product. The
Pauli covariant contracted with a test vector a is [G(q),G(a)]/(4m),
where q is outgoing minus incoming momentum.
-/
namespace FromAxioms.FormFactor
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

def G (p : Four) : SpinMatrix := (-I) • slash gam p
def g (p a : Four) : ℂ := -(dot p a : ℂ)
def S (u v : Spinor) := sandwich u v 1
def J (a : Four) (u v : Spinor) := sandwich u v (G a)
def pauli (m : ℝ) (q a : Four) : SpinMatrix :=
  (4*(m:ℂ))⁻¹ • (G q * G a - G a * G q)

def vertex (m : ℝ) (q a : Four) (f₁ f₂ : ℂ) :=
  f₁ • G a + f₂ • pauli m q a

theorem scalar (u v : Spinor) (z : ℂ) (A : SpinMatrix) :
    sandwich u v (z • A) = z * sandwich u v A := by
  rw [sandwich,smul_mulVec,dotProduct_smul,smul_eq_mul,sandwich]

theorem G_sub (p k : Four) : G (p-k) = G p - G k := by
  rw [G,G,G,QED.slash_sub,smul_sub]

theorem clifford (p k : Four) :
    G p * G k + G k * G p = (2*g p k) • (1 : SpinMatrix) := by
  rw [G,G,smul_mul_smul_comm,smul_mul_smul_comm,← smul_add,Soft.slash_anticomm _ Soft.gam_clifford,
    QED.real_smul_matrix,smul_smul,neg_mul_neg,Complex.I_mul_I,g]
  congr 1
  push_cast
  ring

theorem square (p : Four) : G p * G p = g p p • (1 : SpinMatrix) := by
  apply QED.eq_of_add_self_eq
  rw [clifford,two_mul,add_smul]

structure External (m : ℝ) (p k : Four) (u v : Spinor) : Prop where
  left : v ᵥ* G k = (m:ℂ) • v
  right : G p *ᵥ u = (m:ℂ) • u

variable {m : ℝ} {p k : Four} {u v : Spinor}

theorem external (hu : dirac m p *ᵥ u = 0) (hv : v ᵥ* dirac m k = 0) :
    External m p k u v := by
  rw [dirac,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hu
  rw [dirac,vecMul_sub,vecMul_smul,vecMul_one,sub_eq_zero] at hv
  constructor
  · rw [G,vecMul_smul,hv,smul_smul,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  · rw [G,smul_mulVec,hu,smul_smul,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem External.outgoing (h : External m p k u v) (M : SpinMatrix) :
    sandwich u v (G k * M) = m * sandwich u v M := by
  rw [sandwich,← mulVec_mulVec,dotProduct_mulVec,h.left,smul_dotProduct,smul_eq_mul,sandwich]

theorem External.incoming (h : External m p k u v) (M : SpinMatrix) :
    sandwich u v (M * G p) = m * sandwich u v M := by
  rw [sandwich,← mulVec_mulVec,h.right,mulVec_smul,dotProduct_smul,smul_eq_mul,sandwich]

theorem shift (p a : Four) : G p * G a = (2*g p a) • (1 : SpinMatrix) - G a * G p :=
  eq_sub_of_add_eq (clifford p a)

theorem gordon (hm : 0 < m) (h : External m p k u v) (a : Four) :
    sandwich u v (pauli m (k-p) a) =
      J a u v - (g p a + g k a)/(2*(m:ℂ)) * S u v := by
  rw [pauli,scalar,G_sub,sub_mul,mul_sub,sandwich_sub,sandwich_sub,sandwich_sub,
    h.outgoing,h.incoming,shift p a,show G a * G k = _ from eq_sub_of_add_eq'
      (clifford k a),sandwich_sub,sandwich_sub,h.incoming,h.outgoing,scalar,scalar,J,S]
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring


end
end FromAxioms.FormFactor
