import math.QuadraticWidths

/-!
# Which width histories are possible?

An arbitrary smooth positive definite curve Q, normalized by Q(s) = I
and Q'(s) = 0, comes from a unique smooth symmetric Jacobi coefficient.
Solve QS + SQ = Q' for the symmetric matrix S, then use the real part of
the Riccati equation. No diagonalization or commuting hypothesis is needed.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Holography
open scoped Matrix.Norms.Operator ContDiff

variable {m : ℕ} [NeZero m]

namespace Width

def lyapunov (m : ℕ) [NeZero m] :
    Screen m →L[ℝ] Screen m →L[ℝ] Screen m :=
  ContinuousLinearMap.mul ℝ _ + (ContinuousLinearMap.mul ℝ (Screen m)).flip

private theorem invertible {A : Screen m} (p : A.PosDef) :
    IsUnit (lyapunov m A) := by
  have inj : Function.Injective (lyapunov m A) := fun _ _ eq => Tidal.sylvester p eq
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨inj,(LinearMap.injective_iff_surjective (f := (lyapunov m A).toLinearMap)).mp inj⟩

def slope (Q : ℝ → Screen m) (t : ℝ) :=
  Ring.inverse (lyapunov m (Q t)) (deriv Q t)

def force (Q : ℝ → Screen m) (t : ℝ) :=
  (Q t)⁻¹ * (Q t)⁻¹ - deriv (slope Q) t - slope Q t * slope Q t

structure Admissible (Q : ℝ → Screen m) (s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Q
  pos : ∀ t, (Q t).PosDef
  start : Q s = 1
  rest : deriv Q s = 0

omit [NeZero m] in
private theorem derivative_symm {Q : ℝ → Screen m} (sm : ContDiff ℝ ∞ Q)
    (sy : ∀ t, (Q t).IsSymm) (t : ℝ) : (deriv Q t).IsSymm := by
  have d := hasDerivAt_transpose ((sm.differentiable (by simp) t).hasDerivAt)
  rw [show (fun u => (Q u)ᵀ) = Q from funext fun u => (sy u).eq] at d
  exact d.deriv.symm

private theorem inverse_smooth {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {f : ℝ → A} (sm : ContDiff ℝ ∞ f) (u : ∀ t, IsUnit (f t)) :
    ContDiff ℝ ∞ (Ring.inverse ∘ f) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (contDiffAt_ringInverse ℝ (u t).unit).comp t sm.contDiffAt

private theorem solve_smooth {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (op : A →L[ℝ] A →L[ℝ] A) {f : ℝ → A}
    (sm : ContDiff ℝ ∞ f) (u : ∀ t, IsUnit (op (f t))) :
    ContDiff ℝ ∞ (fun t => Ring.inverse (op (f t)) (deriv f t)) :=
  (inverse_smooth (op.contDiff.comp sm) u).clm_apply (contDiff_infty_iff_deriv.mp sm).2

namespace Admissible

variable {Q : ℝ → Screen m} {s : ℝ} (a : Admissible Q s)
include a

omit [NeZero m] in
theorem symm (t : ℝ) : (Q t).IsSymm := by
  simpa only [IsSymm, conjTranspose_eq_transpose_of_trivial] using (a.pos t).isHermitian.eq

theorem solve (t : ℝ) : Q t * slope Q t + slope Q t * Q t = deriv Q t := by
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (invertible (a.pos t))) (deriv Q t)

theorem slope_symm (t : ℝ) : (slope Q t).IsSymm := by
  apply Tidal.sylvester (a.pos t)
  have e := congrArg Matrix.transpose (a.solve t)
  rw [transpose_add,transpose_mul,transpose_mul,(a.symm t).eq,
    (derivative_symm a.smooth a.symm t).eq,add_comm] at e
  exact e.trans (a.solve t).symm

theorem slope_smooth : ContDiff ℝ ∞ (slope Q) := by
  exact solve_smooth (A := Screen m) (lyapunov m) a.smooth (fun t => invertible (a.pos t))

theorem force_smooth : ContDiff ℝ ∞ (force Q) := by
  have inv : ContDiff ℝ ∞ (fun t => (Q t)⁻¹) := by
    simp_rw [nonsing_inv_eq_ringInverse]
    exact inverse_smooth a.smooth (fun t => (a.pos t).isUnit)
  have h := a.slope_smooth
  exact ((inv.mul inv).sub (contDiff_infty_iff_deriv.mp h).2).sub (h.mul h)

theorem force_symm (t : ℝ) : (force Q t).IsSymm := by
  have e : ((Q t)⁻¹)ᵀ = (Q t)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_iff.mpr (a.pos t)).isHermitian.eq
  simp only [force,IsSymm,transpose_sub,transpose_mul,e,(a.slope_symm t).eq,
    (derivative_symm a.slope_smooth a.slope_symm t).eq]

/-- The Jacobi coefficient is computed solely from Q. -/
def field (a : Admissible Q s) : Tidal m :=
  ⟨force Q, a.force_smooth.continuous, a.force_symm⟩

private theorem width_rate (t : ℝ) :
    HasDerivAt Q (slope Q t * Q t + (slope Q t * Q t)ᵀ) t := by
  rw [transpose_mul, (a.symm t).eq, (a.slope_symm t).eq, add_comm, a.solve]
  exact (a.smooth.differentiable (by simp) t).hasDerivAt

omit a [NeZero m] in
private theorem cross_algebra (A B S D : Screen m) (inv : B * A = 1) :
    D * A + S * (S * A + A * S) = B + S * A * S - (B * B - D - S * S) * A := by
  rw [sub_mul,sub_mul,mul_assoc B,inv,mul_one]
  noncomm_ring

private theorem cross_rate (t : ℝ) :
    HasDerivAt (fun u => slope Q u * Q u)
      ((Q t)⁻¹ + slope Q t * Q t * slope Q t - force Q t * Q t) t := by
  apply (Raychaudhuri.hasDerivAt_mul
    (a.slope_smooth.differentiable (by simp) t).hasDerivAt (a.width_rate t)).congr_deriv
  rw [transpose_mul, (a.symm t).eq, (a.slope_symm t).eq]
  exact cross_algebra _ _ _ _ (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (a.pos t).isUnit))

omit a [NeZero m] in
private theorem spread_algebra (A B S D : Screen m) (inv : B * A = 1) (rev : A * B = 1) :
    -(B * (S * A + A * S) * B) + ((D * A + S * (S * A + A * S)) * S + S * A * D) =
      -((B * B - D - S * S) * (A * S)) - S * A * (B * B - D - S * S) := by
  have cut : B * (S * A + A * S) * B = B * S + S * B := by
    rw [mul_add,add_mul,mul_assoc,mul_assoc S,rev,mul_one,← mul_assoc _ A S,inv,one_mul]
  rw [cut,sub_mul,sub_mul,mul_sub,mul_sub,
    ← mul_assoc _ A S, mul_assoc B,inv,mul_one,
    ← mul_assoc _ B B,mul_assoc S A B,rev,mul_one]
  noncomm_ring

private theorem spread_rate (t : ℝ) :
    HasDerivAt (fun u => (Q u)⁻¹ + slope Q u * Q u * slope Q u)
      (-(force Q t * (slope Q t * Q t)ᵀ) - slope Q t * Q t * force Q t) t := by
  have unit := (isUnit_iff_isUnit_det _).mp (a.pos t).isUnit
  have inv := nonsing_inv_mul _ unit
  have rev := mul_nonsing_inv _ unit
  have d := (a.slope_smooth.differentiable (by simp) t).hasDerivAt
  apply ((Raychaudhuri.hasDerivAt_inv (a.width_rate t) (isUnit_iff_ne_zero.mp unit)).fun_add
    (Raychaudhuri.hasDerivAt_mul (Raychaudhuri.hasDerivAt_mul d (a.width_rate t)) d)).congr_deriv
  rw [transpose_mul,(a.symm t).eq,(a.slope_symm t).eq]
  exact spread_algebra _ _ _ _ inv rev

/-- Verify all three moment equations, then use uniqueness of the linear flow. -/
theorem realized : a.field.width s = Q := by
  have z : slope Q s = 0 := by simp [slope, a.rest]
  refine a.field.width_unique s Q (fun t => slope Q t * Q t)
    (fun t => (Q t)⁻¹ + slope Q t * Q t * slope Q t) a.start
    (by simp [z]) (by simp [z,a.start]) a.width_rate a.cross_rate a.spread_rate

theorem unique {F : Tidal m} (eq : F.width s = Q) : F.K = force Q := by
  funext t
  have w := eq.trans a.realized.symm
  exact F.force_of_jet s t a.field (congrFun w t)
    (by rw [w]) (by rw [w])

end Admissible
end Width
end
end Theory.JacobiEvolution
