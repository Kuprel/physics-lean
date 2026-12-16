import FromAxioms.ComptonLines

/-!
# Spinor components for the four photon polarization pairs

Each column already contains the sum of both diagrams. The terms
in the squared amplitude therefore include their interference.
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

theorem act (p : Four) (v : Spinor) :
    slash gam p *ᵥ v =
      ![((p 0:ℂ)+p 3)*v 2 + ((p 1:ℂ)-I*p 2)*v 3,
        ((p 1:ℂ)+I*p 2)*v 2 + ((p 0:ℂ)-p 3)*v 3,
        ((p 3:ℂ)-p 0)*v 0 + ((p 1:ℂ)-I*p 2)*v 1,
        ((p 1:ℂ)+I*p 2)*v 0 - ((p 0:ℂ)+p 3)*v 1] := by
  ext i
  fin_cases i <;>
    simp [slash,gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,mulVec,dotProduct,Fin.sum_univ_four,
      Complex.real_smul,Forces.vec4_2,Forces.vec4_3] <;> ring_nf
  all_goals simp

def components (s c : ℂ) (j a b : Fin 2) : Spinor :=
  ![ ![ ![![-I*(1+3*c),-I*s,c-1,-s],![c-1,-s,I*(1-c),I*s]],
        ![![c-1,s,I*(1-c),-I*s],![-I*(3+c),-I*s,1-c,-s]] ],
     ![ ![![-I*s,I*(1-c),-s,1+3*c],![s,c-1,-I*s,I*(1-c)]],
        ![![-s,c-1,I*s,I*(1-c)],![-I*s,-I*(1-c),-s,3+c]] ] ] j a b

set_option maxHeartbeats 1200000 in
theorem table {s c : ℝ} (hc : s^2+c^2 = 1) (j a b : Fin 2) :
    reduced s c j a b = components s c j a b := by
  have h : (s:ℂ)^2 = 1-(c:ℂ)^2 := by
    apply eq_sub_of_add_eq
    exact_mod_cast hc
  simp only [reduced,act]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [components,pol,ray,rest,restIn,Forces.vec4_2,Forces.vec4_3]
  all_goals ring_nf
  all_goals simp [Complex.I_sq,h] <;> (repeat' apply And.intro) <;> ring


end
end FromAxioms.Compton
