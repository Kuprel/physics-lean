import math.AxialGaussian

/-!
# Product formula for the covariant heat operator
-/
namespace Theory.Axial
open QEDScattering (Four SpinMatrix)
open QEDLoop (unit)
open scoped Matrix.Norms.Operator
noncomputable section
variable {A : Connection} {u v : Field} {s : Four → ℝ}

theorem cov_smooth (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u) (i : Index) :
    Differentiable ℝ (cov A i u) :=
  ((dx_diff hu i).differentiable one_ne_zero).add ((hA i).smul (hu.differentiable (by norm_num)))

set_option backward.isDefEq.respectTransparency false in
theorem cov_add (A : Connection) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (i : Index) :
    cov A i (fun y => u y + v y) = fun x => cov A i u x + cov A i v x := by
  funext x
  simp only [cov,dx,fderiv_fun_add (hu x) (hv x),add_apply,smul_add]
  abel

theorem cov_mul (A : Connection) (hs : Differentiable ℝ s) (hu : Differentiable ℝ u)
    (i : Index) :
    cov A i (fun y => s y • u y) = fun x => s x • cov A i u x + dx i s x • u x := by
  funext x
  simp only [cov,dx,fderiv_fun_smul (hs x) (hu x),add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_add,smul_comm (A i x) (s x)]
  abel

theorem twice_mul (hA : ∀ i, Differentiable ℝ (A i)) (hs : ContDiff ℝ 2 s)
    (hu : ContDiff ℝ 2 u) (i : Index) (x : Four) :
    cov A i (cov A i (fun y => s y • u y)) x =
      (dx i (dx i s) x) • u x + (2 * dx i s x) • cov A i u x +
        s x • cov A i (cov A i u) x := by
  have ds := hs.differentiable (by norm_num)
  have du := hu.differentiable (by norm_num)
  have h₁ := cov_smooth hA hu i
  have h₂ : Differentiable ℝ (dx i s) :=
    ((hs.fderiv_right (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).clm_apply
      contDiff_const).differentiable one_ne_zero
  rw [cov_mul A ds du,cov_add A (ds.fun_smul h₁) (h₂.fun_smul du),cov_mul A ds h₁,cov_mul A h₂ du]
  module

theorem heat_product (hA : ∀ i, Differentiable ℝ (A i)) (q : ℝ) (F : Four → Form)
    (hs : ContDiff ℝ 2 s) (hu : ContDiff ℝ 2 u) (x : Four) :
    heatOp A q F (fun y => s y • u y) x =
      (∑ i, dx i (dx i s) x) • u x + (∑ i, (2 * dx i s x) • cov A i u x) +
      s x • heatOp A q F u x := by
  simp only [heatOp,laplace,twice_mul hA hs hu,Matrix.mul_smul,Finset.sum_add_distrib,
    Finset.sum_smul,Finset.smul_sum,smul_add]
  abel

theorem radial_cov (A : Connection) (u : Field) (x : Four)
    (h : ∑ i, (x i:ℂ) * A i x = 0) :
    ∑ i, x i • cov A i u x = fderiv ℝ u x x := by
  have he : ∑ i, x i • unit i = x := by
    ext j
    simp [unit,Pi.single_apply,Finset.sum_apply]
  simp only [cov,dx,smul_add,Finset.sum_add_distrib,← map_smul,← map_sum,he,
    ← smul_assoc,Complex.real_smul,← Finset.sum_smul,h,zero_smul,add_zero]
  rfl

theorem heat_affine (hA : ∀ i, Differentiable ℝ (A i)) (q : ℝ) (F : Four → Form)
    (hu : ContDiff ℝ 2 u) (t : ℝ) (x : Four) :
    heatOp A q F (fun y => 1 + t • u y) x =
      heatOp A q F (fun _ => 1) x + t • heatOp A q F u x := by
  have hs (i : Index) (v : Field) (hv : Differentiable ℝ v) :
      cov A i (fun y => t • v y) = fun y => t • cov A i v y := by
    simpa [dx] using cov_mul A (differentiable_const t) hv i
  have h₀ (i : Index) : Differentiable ℝ (cov A i (fun _ => 1)) :=
    cov_smooth hA contDiff_const i
  have du := hu.differentiable (by norm_num)
  have he (i : Index) : cov A i (cov A i (fun y => 1 + t • u y)) x =
      cov A i (cov A i (fun _ => 1)) x + t • cov A i (cov A i u) x := by
    rw [cov_add A (differentiable_const _) (show Differentiable ℝ (fun y => t • u y) from du.const_smul t),hs i u du,
      cov_add A (h₀ i) (show Differentiable ℝ (fun y => t • cov A i u y) from
        (cov_smooth hA hu i).const_smul t),hs _ _ (cov_smooth hA hu i)]
  simp only [heatOp,laplace,he,Finset.sum_add_distrib,← Finset.smul_sum,
    Matrix.mul_add,Matrix.mul_smul,smul_add]
  abel

end
end Theory.Axial
