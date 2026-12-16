import FromAxioms.ComptonBasis

/-!
# The unpolarized spin and polarization sum
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

def quadratic (M : SpinMatrix) (u : Spinor) := star u ⬝ᵥ M *ᵥ u

theorem outer (v u : Spinor) : quadratic (vecMulVec v (star v)) u =
    ((‖star v ⬝ᵥ u‖^2 : ℝ) : ℂ) := by
  rw [quadratic,dotProduct_mulVec,vecMul_vecMulVec,smul_dotProduct,star_dotProduct u v,
    smul_eq_mul,Complex.ofReal_pow,← Complex.conj_mul']
  rfl

theorem summed {m E X Z : ℝ} (h : shell m E X Z) (u : Spinor) :
    (∑ i, ‖star (basis m E X Z i) ⬝ᵥ u‖^2) =
      2*(E+m)*(quadratic (recoil m E X Z) u).re := by
  have he := congrArg (fun M => quadratic M u) (complete h)
  have ha (A B) : quadratic (A+B) u = quadratic A u + quadratic B u := by
    rw [quadratic,add_mulVec,dotProduct_add,quadratic,quadratic]
  have hs (c : ℂ) (A) : quadratic (c • A) u = c * quadratic A u := by
    rw [quadratic,smul_mulVec,dotProduct_smul,smul_eq_mul,quadratic]
  simp only [ha,hs,outer] at he
  have hr := congrArg Complex.re he
  rw [Fin.sum_univ_two]
  simpa [basis,-Complex.ofReal_pow] using hr

def total (m E X Z s c : ℝ) : ℂ :=
  ∑ j, ∑ a, ∑ b, quadratic (recoil m E X Z) (reduced s c j a b)

set_option maxHeartbeats 1800000 in
theorem trace_value {s c : ℝ} (hc : s^2+c^2 = 1) (m E X Z : ℝ) :
    total m E X Z s c =
      ((16*(-s^2*m + (4-s^2)*E - s*(1+c)*X - (1+c)^2*Z) : ℝ) : ℂ) := by
  have h : (s:ℂ)^2 = 1-(c:ℂ)^2 := eq_sub_of_add_eq (by exact_mod_cast hc)
  simp only [total,table hc,Fin.sum_univ_two]
  simp [quadratic,components,recoil,mulVec,dotProduct,Fin.sum_univ_four,
    Forces.vec4_2,Forces.vec4_3]
  ring_nf
  have h₃ : conj (3:ℂ) = 3 := by
    rw [show (3:ℂ) = 1+1+1 by norm_num]
    simp
  simp [h,Complex.I_sq,h₃]
  ring


end
end FromAxioms.Compton
