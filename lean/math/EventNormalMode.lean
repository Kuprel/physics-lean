import math.EventSphericalTransport

/-!
# The component perpendicular to the orbital plane

Choose a single laboratory axis normal to the orbital plane.
Its sign and the two in-plane axes are arbitrary. The entire
normal row of the coupled Jacobi transfer follows from the scalar
oscillator equation, including when a transfer block is singular.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Matrix Orbital Raychaudhuri JacobiEvolution Coupled
open scoped Matrix.Norms.Operator

def Aligned (Q : Mat) := Q*Qᵀ = 1 ∧ Q 0 1 = 0 ∧ Q 2 1 = 0

theorem aligned_one : Aligned 1 := by simp [Aligned]

def Mode (F : Tidal 3) (v : ℝ) :=
  ∀ (t : ℝ) (M : Mat) (j : Fin 3), (F.K t * M) 1 j = v * M 1 j

theorem mode (S : Site) {Q : Mat} (o : Aligned Q) : Mode (S.experiment Q) S.vertical := by
  intro t M j
  let R := S.rotate t * Q
  have w : Rᵀ*R = 1 := by
    apply mul_eq_one_comm.mp
    rw [show R = S.rotate t * Q from rfl,transpose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc (S.rotate t) Q,o.1,mul_one,S.orthogonal]
  have z : R 0 1 = 0 ∧ R 2 1 = 0 := by
    simp only [R,Matrix.mul_apply,Fin.sum_univ_three,o.2.1,o.2.2]
    simp [Site.rotate]
  have b (i : Fin 3) : (Rᵀ*S.tides) 1 i = S.vertical * Rᵀ 1 i := by
    fin_cases i <;> simp [Site.tides,z.1,z.2,mul_comm]
  change (Rᵀ * S.tides * R * M) 1 j = _
  conv_rhs =>
    rw [← Matrix.one_mul M,← w,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [b,mul_assoc]

def osc (v t : ℝ) := cos (√v*t)
def drift (v t : ℝ) := sin (√v*t)/√v

theorem norm {v : ℝ} (p : 0 < v) (t : ℝ) : osc v t^2 + v*drift v t^2 = 1 := by
  rw [osc,drift,div_pow,sq_sqrt p.le,mul_div_cancel₀ _ p.ne',add_comm,sin_sq_add_cos_sq]

theorem harmonic {f g : ℝ → ℝ} {v : ℝ} (p : 0 < v)
    (a : ∀ u, HasDerivAt f (g u) u)
    (b : ∀ u, HasDerivAt g (-(v*f u)) u) (t : ℝ) :
    f t = osc v t * f 0 + drift v t * g 0 ∧
    g t = -(v*drift v t) * f 0 + osc v t * g 0 := by
  let x (u : ℝ) := √v*(t-u)
  have d (u : ℝ) : HasDerivAt x (-√v) u := by
    simpa only [mul_neg,mul_one] using ((hasDerivAt_id' u).const_sub t).const_mul (√v)
  have k := sqrt_pos.mpr p
  have l (u : ℝ) : HasDerivAt (fun s => cos (x s)*f s+sin (x s)/√v*g s) 0 u := by
    apply ((((d u).cos).mul (a u)).add (((d u).sin.div_const (√v)).mul (b u))).congr_deriv
    field_simp
    linear_combination sin (x u)*f u * sq_sqrt p.le
  have r (u : ℝ) : HasDerivAt (fun s => -√v*sin (x s)*f s+cos (x s)*g s) 0 u := by
    apply ((((d u).sin.const_mul (-√v)).mul (a u)).add ((d u).cos.mul (b u))).congr_deriv
    nlinarith only [congrArg (fun y => y*cos (x u)*f u) (sq_sqrt p.le)]
  have m := is_const_of_deriv_eq_zero (fun i => (l i).differentiableAt) (fun i => (l i).deriv) t 0
  have n := is_const_of_deriv_eq_zero (fun i => (r i).differentiableAt) (fun i => (r i).deriv) t 0
  have e : v * drift v t = √v * sin (√v*t) := by
    rw [drift]
    field_simp
    rw [sq_sqrt p.le]
  rw [e]
  simpa [x,osc,drift,neg_mul] using And.intro m n

theorem Mode.transfer {F : Tidal 3} {v : ℝ} (m : Mode F v) (p : 0 < v)
    (t : ℝ) (j : Fin 3) :
    A F t 1 j = osc v t * (1:Mat) 1 j ∧ B F t 1 j = drift v t * (1:Mat) 1 j ∧
    C F t 1 j = -(v*drift v t) * (1:Mat) 1 j ∧ D F t 1 j = osc v t * (1:Mat) 1 j := by
  have pair (z : Data 3) :=
    harmonic (f:=fun u => J F.K 0 z u 1 j) (g:=fun u => V F.K 0 z u 1 j) p
      (fun u => (hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 z u).velocity 1 j)
      (fun u => by
        have w := (hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 z u).law 1 j
        rw [Matrix.neg_apply,m] at w
        exact w) t
  have a := pair (1,0)
  have b := pair (0,1)
  simp only [JacobiEvolution.J,JacobiEvolution.V,initial F.cont,Matrix.zero_apply,mul_zero,add_zero,zero_add] at a b
  exact ⟨a.1,b.1,a.2,b.2⟩

end
end Theory.EventGeometry.Spherical.Normal
