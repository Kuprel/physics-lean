import math.NullPolarization
import physics.NullStressProfile

/-!
# Polarization of the field and the boost

For a pair of coherent vectors there are three diagonal evaluations
that recover both the mixed normal product and the mixed generator.
This uses polarization of the labels in the one-particle space.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

open Theory.NullStress.Core
variable (v w : Core) (C D : Cut)

theorem kernel_complex (a b : One) :
    (kernel (state C v) a b : ℂ) = realField v C a * realField v C b := by
  have e (y : One) : realField v C y = ↑(2 * (⟪y,label C v⟫_ℂ).re) := by
    rw [realField,linearSymbol,← inner_conj_symm (label C v) y,add_comm,add_conj]
  rw [e,e,kernel,state,normal_coherent,ofReal_mul]

theorem kernel_mix (a b : One) :
    linearSymbol a (label C v) (label C w) * linearSymbol b (label C v) (label C w) =
      combine (kernel (state C (sumLabel v w)) a b)
        (kernel (state C (diffLabel v w)) a b) (kernel (state C (both v w)) a b) := by
  have e (x : One) : realField (both v w) C x =
      realField (sumLabel v w) C x + realField (diffLabel v w) C x := by
    simp only [realField,linearSymbol,label_both,inner_add_right,inner_add_left]
    ring
  have f (x : One) : linearSymbol x (label C v) (label C w) =
      (realField (sumLabel v w) C x + I * realField (diffLabel v w) C x)/2 := by
    rw [field_mix]
    ring
  simp only [kernel_complex,e,f,combine]
  linear_combination realField (diffLabel v w) C a * realField (diffLabel v w) C b / 4 * I_sq

end LinearDomain

end
end Theory.NullStress
