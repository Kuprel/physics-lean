import math.AxialConnection

/-!
# Transport of the first spin coefficient

For each base point, place it at the origin and choose radial gauge.
After extracting the scalar Gaussian, the leading kernel is the identity.
The first transport equation constrains the entire coefficient along
straight radial segments, including its derivatives at the base point.
-/
namespace Theory.Axial
open QEDScattering (SpinMatrix Four)
open QEDLoop (unit)
open scoped Matrix.Norms.Operator
noncomputable section
variable {A : Connection} {q : ℝ} {F : Four → Form} {u : Field}

def scalar (A : Connection) (x : Four) := ∑ i, (dx i (A i) x + A i x * A i x)

theorem scalar_heat (hA : ∀ i, Differentiable ℝ (A i)) (q : ℝ) (F : Four → Form) (x : Four) :
    heatOp A q F (fun _ => 1) x = scalar A x • (1 : SpinMatrix) + spin q (F x) := by
  have h (i : Index) : cov A i (fun _ => 1) = fun y => A i y • (1 : SpinMatrix) := by
    funext y
    simp [cov,dx]
  rw [heatOp,laplace,scalar,Matrix.mul_one,Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,cov,product (hA i x) (differentiableAt_const _)]
  simp [dx,smul_smul,add_smul]

def Transport (A : Connection) (q : ℝ) (F : Four → Form) (u : Field) :=
  ∀ x, u x + fderiv ℝ u x x = heatOp A q F (fun _ => 1) x

theorem radial_grade (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u)
    (h : Transport A q F u) (x : Four) : grade (u x) = 0 := by
  let L := grade.restrictScalars ℝ
  let f : ℝ → ℂ := fun t => L (t • u (t • x))
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hr := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at hr
    have ht := (hu.differentiable (by norm_num) (t • x)).hasFDerivAt.comp_hasDerivAt t hr
    have hg := (hasDerivAt_id' t).fun_smul ht
    apply (L.hasFDerivAt.comp_hasDerivAt t hg).congr_deriv
    simp only [Function.comp_apply,one_smul]
    have he : t • (fderiv ℝ u (t • x)) x + u (t • x) =
        scalar A (t • x) • (1:SpinMatrix) + spin q (F (t • x)) := by
      rw [add_comm, ← scalar_heat hA, ← h (t • x)]
      exact congrArg (u (t • x) + ·) ((fderiv ℝ u (t • x)).map_smul t x).symm
    refine (congrArg L he).trans ?_
    change grade _ = 0
    simp
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa [f,L] using he

theorem graded_heat (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u)
    (h : Transport A q F u) :
    grade (heatOp A q F u 0) = Complex.ofReal (8*q^2*pf (F 0)) := by
  have e := h 0
  rw [map_zero,add_zero,scalar_heat hA] at e
  rw [heatOp,map_add,grade_laplace hA hu (radial_grade hA hu h),zero_add,e,
    mul_add,Matrix.mul_smul,Matrix.mul_one,map_add,map_smul,grade_spin,smul_zero,zero_add,
    grade_square]

end
end Theory.Axial
