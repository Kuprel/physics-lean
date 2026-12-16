import FromAxioms.QEDScattering

/-!
# Electron spin sums in the scattering plane

In the gamma convention of `QEDScattering` the adjoint metric is
−i γ⁰. Use the two rest spinors and the outgoing adjoint rows for
momentum (E,X,0,Z). The latter are written without the common
normalization √(2(E+m)). The completeness identity below does the
sum over the final spin without a choice of phases.
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

def rest (j : Fin 2) : Spinor := ![restIn,![0,1,0,I]] j

def up (m E X Z : ℝ) : Spinor :=
  ![E+(m:ℂ)-Z,-(X:ℂ),I*(E+(m:ℂ)+Z),I*X]

def down (m E X Z : ℝ) : Spinor :=
  ![-(X:ℂ),E+(m:ℂ)+Z,I*X,I*(E+(m:ℂ)-Z)]

def recoil (m E X Z : ℝ) : SpinMatrix :=
  !![E-(Z:ℂ),-X,-I*m,0; -X,E+(Z:ℂ),0,-I*m;
      I*m,0,E+(Z:ℂ),X; 0,I*m,X,E-(Z:ℂ)]

def shell (m E X Z : ℝ) := E^2 = m^2+X^2+Z^2

theorem rest_dirac (m : ℝ) (j : Fin 2) : dirac m ![m,0,0,0] *ᵥ rest j = 0 := by
  rw [dirac,QED.slash_rest]
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [rest,restIn,Soft.g0,mulVec,dotProduct,Fin.sum_univ_four,Complex.real_smul] <;>
    ring_nf <;> simp

theorem rest_norm (j k : Fin 2) :
    star (rest j) ⬝ᵥ rest k = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [rest,restIn,dotProduct,Fin.sum_univ_four,Forces.vec4_2,Forces.vec4_3]

variable {m E X Z : ℝ}

theorem complete (h : shell m E X Z) :
    vecMulVec (up m E X Z) (star (up m E X Z)) +
    vecMulVec (down m E X Z) (star (down m E X Z)) =
      (2*((E:ℂ)+m)) • recoil m E X Z := by
  have he : (E:ℂ)^2 = (m:ℂ)^2+(X:ℂ)^2+(Z:ℂ)^2 := by exact_mod_cast (show E^2 = _ from h)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec,up,down,recoil] <;>
    ring_nf <;> simp [Complex.I_sq,he] <;> ring


def basis (m E X Z : ℝ) (j : Fin 2) : Spinor :=
  ![up m E X Z,down m E X Z] j

theorem outgoing_dirac (h : shell m E X Z) (j : Fin 2) :
    star (basis m E X Z j) ᵥ* dirac m ![E,X,0,Z] = 0 := by
  have he : (E:ℂ)^2 = (m:ℂ)^2+(X:ℂ)^2+(Z:ℂ)^2 := by exact_mod_cast (show E^2 = _ from h)
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [basis,up,down,dirac,slash,Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,
      vecMul,dotProduct,Fin.sum_univ_four,Complex.real_smul,Forces.vec4_2,Forces.vec4_3] <;>
    ring_nf <;> simp [Complex.I_sq,he] <;> ring

theorem outgoing_norm (h : shell m E X Z) (j k : Fin 2) :
    star (basis m E X Z j) ⬝ᵥ basis m E X Z k =
      if j = k then ((2*(E+m)*(2*E) : ℝ) : ℂ) else 0 := by
  have he : (E:ℂ)^2 = (m:ℂ)^2+(X:ℂ)^2+(Z:ℂ)^2 := by exact_mod_cast (show E^2 = _ from h)
  fin_cases j <;> fin_cases k <;>
    simp [basis,up,down,dotProduct,Fin.sum_univ_four,Forces.vec4_2,Forces.vec4_3] <;>
    ring_nf <;> simp [Complex.I_sq,he] <;> ring


end
end FromAxioms.Compton
