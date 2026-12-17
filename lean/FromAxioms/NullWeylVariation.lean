import FromAxioms.NullMixedCharge

/-!
# Adding mixed Weyl matrix elements

Take real parts only after weighting a complex matrix element. The
closure argument keeps track of the two real derivatives at the
origin, their removal of the vacuum term and the derivative of
the modular matrix element in the same pair of vectors.
-/
namespace FromAxioms.NullStress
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

theorem Variation.zero (C : Cut) (ℏ : ℝ) (z : ℂ) (A t : ℝ) :
    Variation C ℏ z A t (fun _ _ _ _ => 0) (fun _ => 0) := by
  obtain ⟨v,_⟩ := Mode.visible 0
  refine ⟨fun _ _ => 0,0,by simp,by simp; exact hasDerivAt_const _ _,hasDerivAt_const _ _,?_⟩
  simpa using (coherent (Core.simple v 0) C ℏ 0 z A t).mul 0

def weighted (x y : Space C) (c : ℂ) (a b : One) (r s : ℝ) :=
  (c * (product (field C a) (field C b) r s x y /
    product (field C a) (field C b) r s (C.coherent 0) (C.coherent 0))).re

def Pair (ℏ m : ℝ) (z : ℂ) (A t : ℝ) (x y : Space C) : Prop :=
  ∀ c : ℂ, Variation C ℏ z A t (weighted x y c)
    (fun s => c * matrix C x y (Disk.region z A) m t s)

open FromAxioms.NullStress.Core in
theorem pair_coherent (h : 0 < ℏ) (m : ℝ) (z : ℂ) (A t : ℝ) (C : Cut) (v w : Core) :
    Pair ℏ m z A t (state C v) (state C w) := by
  intro c
  let k := c * ⟪state C v,state C w⟫_ℂ
  let u := fun a => linearSymbol a (label C v) (label C w)
  have e (a b : One) : weighted (state C v) (state C w) c a b =
      fun r s : ℝ => (k * exp (I*r*u a) * exp (I*s*u b)).re := by
    funext r s
    simp only [weighted,k,u,state,product_matrix,mul_assoc]
  refine ⟨fun a b => (k * (u a * u b)).re,_,
    ?_,?_,(matrix_deriv v w C (Disk.region z A) m t).const_mul c,?_⟩
  · intro a b r
    rw [e]
    exact (phase_deriv _ _).differentiableAt
  · intro a b
    rw [e,← neg_re,← mul_assoc]
    exact mixed_deriv _ _ _
  have g := mixed_profile v w C m t h z A k
  rw [show I * (c * (⟪state C v,state C w⟫_ℂ *
      deriv (v.coefficient w C ((Disk.region z A).moveBy C t)) 0)) =
      k * energy v w C (Disk.region z A) t by unfold k energy; ring]
  exact g

end LinearDomain

end
end FromAxioms.NullStress
