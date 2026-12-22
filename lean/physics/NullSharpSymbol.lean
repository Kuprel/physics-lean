import math.NullSharpSymbol
import physics.NullSymplectic

/-!
# Sharp field symbols and the coherent domain

These normalized exponential vectors are total. The vacuum-subtracted
two-point function on them is a product of classical fields, so the
canonical null stress of a coherent excitation is the square of its
classical null derivative.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Core

def state (C : Cut) (v : Core) := C.coherent (label C v)

theorem coherent_total (C : Cut) : CyclicIsometry.Total (state C) := by
  intro x h
  apply C.coherent_total
  intro y
  exact (dense C).induction_on y
    (p:=fun z => ⟪C.coherent z,x⟫_ℂ = 0)
    (isClosed_eq (C.coherent_cont.inner continuous_const) continuous_const) h

variable (v w : Core) (C : Cut)

theorem field_deriv (ℏ : ℝ) (p : Plane) (u : ℝ) :
    HasDerivAt (v.symbol w ℏ p) (v.differentiated w ℏ p u) u :=
  ((v.line p).potential_deriv ℏ u).star.add ((w.line p).potential_deriv ℏ u)

theorem sharp_matrix (ℏ : ℝ) (z : ℂ) (u b a : ℝ) :
    Tendsto (fun n => matrixNormal C (probe C ℏ z u 0 n) (probe C ℏ z b a n)
      (label C v) (label C w)) atTop
      (𝓝 (⟪state C v,state C w⟫_ℂ * v.symbol w ℏ (z.re,z.im) u *
        v.symbol w ℏ (z.re,z.im) b).re) := by
  simp only [matrix_symbol]
  exact continuous_re.continuousAt.tendsto.comp
    (((linear_limit v w C ℏ z u 0).const_mul _).mul (linear_limit v w C ℏ z b a))

theorem solution_deriv (ℏ : ℝ) (z : ℂ) (u : ℝ) :
    HasDerivAt (v.solution ℏ z) (v.derivative ℏ z u) u :=
  (real_part_deriv ((v.line _).potential_deriv ℏ u)).const_mul 2

theorem sharp_covariance (ℏ : ℝ) (z : ℂ) (u b a : ℝ) :
    Tendsto (regulated (state C v) ℏ z u b a) atTop
      (𝓝 (v.solution ℏ z u * v.solution ℏ z b)) := by
  unfold regulated
  simp only [state,normal_coherent]
  exact (((continuous_re.continuousAt.tendsto.comp
    (sharp_field C v ℏ z u 0)).const_mul 2)).mul
      ((continuous_re.continuousAt.tendsto.comp (sharp_field C v ℏ z b a)).const_mul 2)

theorem covariance_eq (ℏ : ℝ) (z : ℂ) (u b : ℝ) :
    covariance (state C v) ℏ z u b = v.solution ℏ z u * v.solution ℏ z b :=
  (v.sharp_covariance C ℏ z u b 0).limUnder_eq

theorem first_eq (ℏ : ℝ) (z : ℂ) (u b : ℝ) :
    first (state C v) ℏ z u b = v.derivative ℏ z u * v.solution ℏ z b := by
  simp only [first,covariance_eq]
  exact ((v.solution_deriv ℏ z u).mul_const _).deriv

theorem canonical (ℏ : ℝ) (z : ℂ) (u : ℝ) :
    stress (state C v) ℏ u z = (v.derivative ℏ z u)^2 := by
  simp only [stress,funext (v.first_eq C ℏ z u),sq]
  exact ((v.solution_deriv ℏ z u).const_mul _).deriv

theorem smooth (ℏ : ℝ) (z : ℂ) : SmoothAt (state C v) ℏ z := by
  constructor
  · exact fun _ _ _ _ => twice_coherent _ _ _ _
  · intro u b a
    rw [covariance_eq]
    exact v.sharp_covariance C ℏ z u b a
  · intro u b
    simp only [covariance_eq]
    exact ((v.solution_deriv ℏ z u).mul_const _).differentiableAt
  intro u
  rw [funext (v.first_eq C ℏ z u)]
  exact ((v.solution_deriv ℏ z u).const_mul _).differentiableAt

end Core

end
end Theory.NullStress
