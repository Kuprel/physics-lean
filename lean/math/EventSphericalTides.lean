import math.EventSphericalFrame

/-!
# The three tidal channels without the vacuum equation
-/

namespace Theory.EventGeometry.Spherical.Site
noncomputable section
open Matrix Orbital

variable (S : Site)

def lower (p : V) : V := S.g *ᵥ p

theorem lower_frame (p : V) :
    S.lower (S.staticFrame p) = ![-S.lapse*p 0,p 1/S.lapse,S.r*p 2,S.r*p 3] := by
  have a := S.root_pos
  have b := S.hr
  funext i
  fin_cases i <;> simp [lower,g,staticFrame,metric,← S.root_sq,
    Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> field_simp

theorem static_isometry (p q : V) : S.lower (S.staticFrame p) ⬝ᵥ S.staticFrame q = eta p q := by
  have a := S.root_pos
  have b := S.hr
  rw [lower_frame]
  simp [dotProduct,Fin.sum_univ_four,staticFrame,eta]
  field_simp

def contraction (p q : V) :=
  ∑ c, ∑ d, p c * q d *
    ∑ b, q b * ∑ a, S.lower p a * S.rm c d a b

theorem contract_pair (p q : V) (c d : Fin 4) :
    (∑ b, q b * ∑ a, S.lower p a * S.rm c d a b) =
      S.sec c d *
        (S.lower p c * S.lower q d - S.lower p d * S.lower q c) := by
  have e (b : Fin 4) : (∑ a, S.lower p a * S.rm c d a b) =
      S.sec c d * (S.lower p c * S.g d b - S.lower p d * S.g c b) := by
    simp only [rm,← mul_assoc,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  simp only [e]
  simp only [lower,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def tide (p q : V) := S.contraction (S.staticFrame p) (S.staticFrame q)

def wedges (p q : V) : ℝ :=
  S.l*(p 0*q 1 - p 1*q 0)^2 + S.a*(p 0*q 2 - p 2*q 0)^2 + S.a*(p 0*q 3 - p 3*q 0)^2
  - S.a*(p 1*q 2 - p 2*q 1)^2 - S.a*(p 1*q 3 - p 3*q 1)^2
  + (1-S.f)*S.r⁻¹^2*(p 2*q 3 - p 3*q 2)^2

theorem cancel (p q : V) (i : Fin 4) :
    S.staticFrame p i * S.lower (S.staticFrame q) i = Circle.sign i * p i * q i := by
  have h := S.root_pos
  have k := S.hr
  rw [lower_frame]
  fin_cases i <;> simp [Circle.sign,staticFrame] <;> field_simp

theorem tide_eq (p q : V) : S.tide p q = S.wedges p q := by
  let term (i j : Fin 4) := S.sec i j *
    (Circle.sign i * p i * p i * (Circle.sign j * q j * q j) - Circle.sign j * q j * p j * (Circle.sign i * p i * q i))
  have e : S.tide p q = ∑ i, ∑ j, term i j := by
    unfold tide contraction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [S.contract_pair]
    unfold term
    rw [← S.cancel p p i,← S.cancel q q j,← S.cancel q p j,← S.cancel p q i]
    ring
  rw [e]
  have h : S.r*S.a*S.r⁻¹ = S.a := by have := S.hr; field_simp
  simp [term,sec,sectional,Fin.sum_univ_four,wedges,Circle.sign,h]
  ring

theorem boosted (x : Axis) :
    S.tide (S.rider.boost (rest x)) (S.rider.boost ![1,0,0,0]) = x ⬝ᵥ S.tides *ᵥ x := by
  have a : x ⬝ᵥ S.tides *ᵥ x =
      S.radial*(x 0)^2 + S.vertical*(x 1)^2 + S.a*(x 2)^2 := by
    simp [tides,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.diagonal_apply]
    ring
  rw [a,S.tide_eq,← S.radial_eq,← S.vertical_eq]
  simp [wedges,Observer.boost,rest]
  linear_combination S.a*(x 2)^2*(S.rider.g^2-S.rider.w^2+1)*S.rider.norm

end
end Theory.EventGeometry.Spherical.Site
