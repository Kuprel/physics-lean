import math.NullMixedCharge

/-!
# Adding mixed Weyl matrix elements

Take real parts only after weighting a complex matrix element. The
closure argument keeps track of the two real derivatives at the
origin, their removal of the vacuum term and the derivative of
the modular matrix element in the same pair of vectors.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

variable {C : Cut} {ℏ : ℝ} {z : ℂ} {A t : ℝ}

abbrev Symbol := One → One → ℝ → ℝ → ℝ

def Variation (C : Cut) (ℏ : ℝ) (z : ℂ) (A t : ℝ) (P : Symbol) (f : ℝ → ℂ) : Prop :=
  ∃ (K : One → One → ℝ) (d : ℂ),
    (∀ a b r, DifferentiableAt ℝ (P a b r) 0) ∧
    (∀ a b, HasDerivAt (fun r => deriv (P a b r) 0) (-(K a b)) 0) ∧
    HasDerivAt f d 0 ∧ Profile C ℏ z A t K (I*d).re

theorem Variation.add {P Q : Symbol} {f g : ℝ → ℂ}
    (h : Variation C ℏ z A t P f) (k : Variation C ℏ z A t Q g) :
    Variation C ℏ z A t (fun a b r s => P a b r s + Q a b r s) (fun u => f u + g u) := by
  obtain ⟨K,d,i,j,l,p⟩ := h
  obtain ⟨L,e,m,n,o,q⟩ := k
  refine ⟨fun a b => K a b + L a b,d+e,
    fun a b r => (i a b r).add (m a b r),?_,l.add o,?_⟩
  · intro a b
    have eq (r : ℝ) : deriv (fun s => P a b r s + Q a b r s) 0 =
        deriv (P a b r) 0 + deriv (Q a b r) 0 :=
      ((i a b r).hasDerivAt.add (m a b r).hasDerivAt).deriv
    simp only [eq,neg_add]
    exact (j a b).add (n a b)
  rw [mul_add,add_re]
  exact p.add q

end LinearDomain

end
end Theory.NullStress
