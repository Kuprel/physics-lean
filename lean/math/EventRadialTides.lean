import math.EventRadialFrame

/-!
# Cancellation of the radial derivative in the moving tidal field

The individual sectional curvatures contain the derivative of the
free function. The extra terms cancel on the velocity of a
circular geodesic. Contraction uses the actual metric.
-/
namespace Theory.EventGeometry.Spherical.Radial.Frame
noncomputable section
open Real Matrix Orbital

variable (B : Frame)

def contraction (p q : V) :=
  ∑ c, ∑ d, p c * q d *
    ∑ b, q b * ∑ a, B.lower p a * B.rm c d a b

theorem contract_pair (p q : V) (c d : Fin 4) :
    (∑ b, q b * ∑ a, B.lower p a * B.rm c d a b) =
      B.sec c d *
        (B.lower p c * B.lower q d - B.lower p d * B.lower q c) := by
  have e (b : Fin 4) : (∑ a, B.lower p a * B.rm c d a b) =
      B.sec c d * (B.lower p c * B.g d b - B.lower p d * B.g c b) := by
    simp only [rm,← mul_assoc,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  simp only [e]
  simp only [lower,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def tide (p q : V) := B.contraction (B.staticFrame p) (B.staticFrame q)

def extra (p q : V) :=
  B.S.r*B.S.a*(p 0*q 1 - p 1*q 0)^2 -
    B.S.f*B.S.r⁻¹*((p 1*q 2 - p 2*q 1)^2+(p 1*q 3 - p 3*q 1)^2)

theorem cancel_static (p q : V) (i : Fin 4) :
    B.staticFrame p i * B.lower (B.staticFrame q) i = Circle.sign i * p i * q i :=
  (B.cancel _ _ i).trans (B.S.cancel p q i)

theorem planes_values :
    let a := B.S.a
    let b := B.S.l+(B.e/B.d)*B.S.r*B.S.a
    let c := B.S.a+(B.e/B.d)*B.S.f*B.S.r⁻¹
    let t := (1-B.S.f)*B.S.r⁻¹^2
    B.sec = !![0,-b,-a,-a; -b,0,-c,-c; -a,-c,0,t; -a,-c,t,0] := by
  have h := B.pos
  have k := B.S.hr
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sec,planes,k.ne'] <;> field_simp <;> ring

set_option maxHeartbeats 1200000 in
theorem tide_eq (p q : V) :
    B.tide p q = B.S.wedges p q + B.e/B.d * B.extra p q := by
  let term (i j : Fin 4) := B.sec i j *
    (Circle.sign i * p i * p i * (Circle.sign j * q j * q j) - Circle.sign j * q j * p j * (Circle.sign i * p i * q i))
  have e : B.tide p q = ∑ i, ∑ j, term i j := by
    unfold tide contraction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [B.contract_pair]
    unfold term
    rw [← B.cancel_static p p i,← B.cancel_static q q j,← B.cancel_static q p j,← B.cancel_static p q i]
    ring
  rw [e]
  simp [term,B.planes_values,Fin.sum_univ_four,Site.wedges,extra,Circle.sign]
  ring

theorem vanishes (x : Axis) :
    B.extra (B.S.rider.boost (rest x)) (B.S.rider.boost ![1,0,0,0]) = 0 := by
  have u : B.S.r*B.S.a*B.S.rider.g^2 =
      B.S.f*B.S.r⁻¹*B.S.rider.w^2 := by
    have z := B.S.hr
    rw [Site.gamma_sq,Site.speed_sq]
    field_simp
  simp [extra,Observer.boost,rest]
  linear_combination (x 0)^2*u

theorem tidal (Q : Mat) (t : ℝ) (x : Axis) :
    x ⬝ᵥ B.S.matrix Q t *ᵥ x =
      B.contraction (B.transported (Q *ᵥ x) t) B.velocity := by
  rw [B.S.isCurvature]
  let a := B.S.rider.boost (rest (B.S.rotate t *ᵥ Q *ᵥ x))
  let b := B.S.rider.boost ![1,0,0,0]
  change B.S.tide a b = B.tide a b
  rw [B.tide_eq,Site.tide_eq,show B.extra a b = 0 from B.vanishes _,mul_zero,add_zero]

end
end Theory.EventGeometry.Spherical.Radial.Frame
