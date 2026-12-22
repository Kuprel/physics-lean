import math.NullProbeBoost

/-!
# Normal ordered symbols on exponential vectors

Divide the Weyl matrix element by the vacuum matrix element before
taking the two derivatives. The contraction and the Weyl phase both
cancel. The remaining product has one creation and one annihilation
contribution in each slot.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open WeylConstruction

def linearSymbol (e v w : One) := ⟪v,e⟫_ℂ + ⟪e,w⟫_ℂ

theorem phase_deriv (c u : ℂ) :
    HasDerivAt (fun b : ℝ => (c * exp (I*b*u)).re) (c * (I*u)).re 0 := by
  have e : HasDerivAt (fun b : ℂ => c * exp (I*b*u)) (c * (I*u)) ((0:ℝ):ℂ) := by
    simpa using (((((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul I).mul_const u).cexp).const_mul c)
  exact e.real_of_complex

theorem mixed_deriv (c u v : ℂ) :
    HasDerivAt (fun r : ℝ => deriv
      (fun b : ℝ => (c * exp (I*r*u) * exp (I*b*v)).re) 0)
        (-(c*u*v)).re 0 := by
  simp_rw [(phase_deriv _ _).deriv]
  have h : -(c*u*v) = c*(I*v)*(I*u) := by linear_combination -c*u*v*I_sq
  rw [h]
  simpa only [show ∀ r : ℝ, c * exp (I*r*u) * (I*v) = c*(I*v)*exp (I*r*u) from
    fun _ => by ring] using phase_deriv (c*(I*v)) u

end
end Theory.NullStress
