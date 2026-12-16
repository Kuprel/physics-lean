import FromAxioms.DiracPauli
import FromAxioms.ComptonBasis

/-!
# Breit-frame charge and spin-flip matrix elements

The initial and final three-momenta are −t and t along z. The
energy transfer vanishes. As in `RecoilSpin`, divide each external
spinor by √(2(E+m)), hence their bilinear by 2(E+m).
-/
namespace FromAxioms.FormFactor
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open Compton (up down)
open Real Filter Topology

def momentum (E t : ℝ) : Four := ![E,0,0,t]
def time : Four := ![1,0,0,0]
def transverse : Four := ![0,1,0,0]

variable {m E t : ℝ}

theorem breit (h : E^2 = m^2+t^2) (j : Fin 2) :
    External m (momentum E (-t)) (momentum E t) (up m E 0 t) (star (Compton.basis m E 0 t j)) := by
  apply external
  · have he : (E:ℂ)^2 = (m:ℂ)^2+(t:ℂ)^2 := by exact_mod_cast h
    rw [dirac,sub_mulVec,smul_mulVec,one_mulVec,Compton.act]
    ext i
    fin_cases i <;> simp [momentum,up,Forces.vec4_2,Forces.vec4_3] <;> ring_nf
    all_goals simp [Complex.I_sq,he] <;> ring
  · exact Compton.outgoing_dirac (by unfold Compton.shell; simpa using h) _

theorem same_spin (h : E^2 = m^2+t^2) :
    J time (up m E 0 t) (star (up m E 0 t)) = 2*(E+(m:ℂ))*(2*m) ∧
    S (up m E 0 t) (star (up m E 0 t)) = 2*(E+(m:ℂ))*(2*E) := by
  have he : (E:ℂ)^2 = (m:ℂ)^2+(t:ℂ)^2 := by exact_mod_cast h
  rw [J,S,sandwich,sandwich,one_mulVec,G,smul_mulVec,Compton.act]
  simp [time,up,dotProduct,Fin.sum_univ_four,Forces.vec4_2,Forces.vec4_3]
  ring_nf
  simp [Complex.I_sq,he]
  constructor <;> ring

theorem flip_spin (m E t : ℝ) :
    J transverse (up m E 0 t) (star (down m E 0 t)) = 2*(E+(m:ℂ))*(2*t) := by
  rw [J,sandwich,G,smul_mulVec,Compton.act]
  simp [transverse,up,down,dotProduct,Fin.sum_univ_four,Forces.vec4_2,Forces.vec4_3]
  ring_nf
  simp [Complex.I_sq]


def matrixElt (m E t : ℝ) (a : Four) (j : Fin 2) (f₁ f₂ : ℂ) :=
  sandwich (up m E 0 t) (star (Compton.basis m E 0 t j))
    (vertex m (momentum E t - momentum E (-t)) a f₁ f₂) / (2*(E+(m:ℂ)))

theorem electric (hm : 0 < m) (hp : 0 < E) (h : E^2 = m^2+t^2) (f₁ f₂ : ℂ) :
    matrixElt m E t time 0 f₁ f₂ = 2*m*(f₁ - (t:ℂ)^2/(m:ℂ)^2*f₂) := by
  have hg (z : ℝ) : g (momentum E z) time = E := by simp [g,time,momentum,QED.dot_expand]
  have he : (E:ℂ)^2 = (m:ℂ)^2+(t:ℂ)^2 := by exact_mod_cast h
  have h₁ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₂ : (E:ℂ)+m ≠ 0 := by exact_mod_cast (add_pos hp hm).ne'
  rw [matrixElt,vertex,sandwich_add,scalar,scalar,gordon hm (breit h 0),hg,hg]
  have hv : Compton.basis m E 0 t 0 = up m E 0 t := rfl
  rw [hv,← J,(same_spin h).1,(same_spin h).2]
  field_simp
  ring_nf
  rw [he]
  ring

theorem magnetic (hm : 0 < m) (hp : 0 < E) (h : E^2 = m^2+t^2) (f₁ f₂ : ℂ) :
    matrixElt m E t transverse 1 f₁ f₂ = 2*t*(f₁+f₂) := by
  have hg (z : ℝ) : g (momentum E z) transverse = 0 := by
    simp [g,transverse,momentum,QED.dot_expand]
  have h₂ : (E:ℂ)+m ≠ 0 := by exact_mod_cast (add_pos hp hm).ne'
  rw [matrixElt,vertex,sandwich_add,scalar,scalar,gordon hm (breit h 1),hg,hg]
  have hv : Compton.basis m E 0 t 1 = down m E 0 t := rfl
  rw [hv,← J,flip_spin,zero_add,zero_div,zero_mul,sub_zero]
  field_simp


end
end FromAxioms.FormFactor
