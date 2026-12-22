import math.LightFrontEntire

/-!
# One state space for all null cuts

Complex totality of the real data and analytic continuation on affine
lines imply cyclicity of the full coherent representation. No unused
Fock directions are lost by restricting the generating family to a cut.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open ScalarCoherent ScalarPlane Submodule
open scoped ClosedSubmodule

theorem ofReal_smul_one (r : ℝ) (x : One) : (r:ℂ) • x = r • x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r:ℂ) x,Lp.coeFn_smul r x] with p a b
  rw [a,b,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]

end
end Theory.LightFront
