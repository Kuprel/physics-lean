import math.EventOrbitCurvature

/-!
# The tidal quadratic form in a static orthonormal frame

Contract the smooth curvature with two vectors. For the observer's unit
velocity U and a rest-space displacement X this is g(X,R(X,U)U).
-/
namespace Theory.EventGeometry.Orbital.Circle
noncomputable section
open Schwarzschild Matrix

variable (C : Circle)

def staticFrame (p : V) : V := ![p 0/C.lapse,C.lapse*p 1,p 2/C.r,p 3/C.r]

def lower (p : V) : V := C.g *ᵥ p

theorem lower_frame (p : V) :
    C.lower (C.staticFrame p) = ![-C.lapse*p 0,p 1/C.lapse,C.r*p 2,C.r*p 3] := by
  have a := C.lapse_pos
  have b := C.hr
  funext i
  fin_cases i <;> simp [lower,g,staticFrame,Schwarzschild.metric,C.lapse_eq,
    Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> field_simp

theorem static_isometry (p q : V) : C.lower (C.staticFrame p) ⬝ᵥ C.staticFrame q = eta p q := by
  have a := C.lapse_pos
  have b := C.hr
  rw [lower_frame]
  simp [dotProduct,Fin.sum_univ_four,staticFrame,eta]
  field_simp

def contraction (t : ℝ) (p q : V) :=
  ∑ c, ∑ d, p c * q d *
    ∑ b, q b * ∑ a, C.lower p a * C.rm t c d a b

theorem contract_pair (t : ℝ) (p q : V) (c d : Fin 4) :
    (∑ b, q b * ∑ a, C.lower p a * C.rm t c d a b) =
      sectional C.m C.r⁻¹ c d *
        (C.lower p c * C.lower q d - C.lower p d * C.lower q c) := by
  have e (b : Fin 4) : (∑ a, C.lower p a * C.rm t c d a b) =
      sectional C.m C.r⁻¹ c d * (C.lower p c * C.g d b - C.lower p d * C.g c b) := by
    simp only [C.rm_eq,← mul_assoc,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  simp only [e]
  simp only [lower,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def tide (t : ℝ) (p q : V) := C.contraction t (C.staticFrame p) (C.staticFrame q)

/-- The six coordinate planes have coefficients 2, −1, −1, −1, −1, 2
in the sectional curvature. The time component contributes a minus sign. -/
def wedges (p q : V) : ℝ :=
  -2*(p 0*q 1 - p 1*q 0)^2 + (p 0*q 2 - p 2*q 0)^2 + (p 0*q 3 - p 3*q 0)^2
  - (p 1*q 2 - p 2*q 1)^2 - (p 1*q 3 - p 3*q 1)^2 + 2*(p 2*q 3 - p 3*q 2)^2

def a := C.m / C.r^3

def sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

theorem cancel (p q : V) (i : Fin 4) :
    C.staticFrame p i * C.lower (C.staticFrame q) i = sign i * p i * q i := by
  have h := C.lapse_pos
  have k := C.hr
  rw [lower_frame]
  fin_cases i <;> simp [sign,staticFrame] <;> field_simp

theorem tide_eq (t : ℝ) (p q : V) : C.tide t p q = C.a * wedges p q := by
  let term (i j : Fin 4) := sectional C.m C.r⁻¹ i j *
    (sign i * p i * p i * (sign j * q j * q j) - sign j * q j * p j * (sign i * p i * q i))
  have e : C.tide t p q = ∑ i, ∑ j, term i j := by
    unfold tide contraction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [C.contract_pair]
    unfold term
    rw [← C.cancel p p i,← C.cancel q q j,← C.cancel q p j,← C.cancel p q i]
    ring
  rw [e]
  simp [term,sectional,Fin.sum_univ_four,wedges,a,sign]
  ring

end
end Theory.EventGeometry.Orbital.Circle
