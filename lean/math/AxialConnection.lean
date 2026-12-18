import math.EuclideanSquare
import math.AxialSpin

/-!
# The gauge-covariant regulator

The Abelian connection is scalar on spin indices. Its curvature is
the commutator of the covariant derivatives. The diagonal of a
covariant kernel is unchanged by a local vector phase.
-/
namespace Theory.Axial
open QEDScattering (SpinMatrix Four)
open QEDLoop (unit contracted twist)
open Complex (I)
open scoped Matrix.Norms.Operator
noncomputable section

abbrev Field := Four → SpinMatrix
abbrev Connection := Index → Four → ℂ

def dx {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Index) (u : Four → V) (x : Four) := fderiv ℝ u x (unit i)

def cov (A : Connection) (i : Index) (u : Field) (x : Four) :=
  dx i u x + A i x • u x

def curvature (A : Connection) (x : Four) (i j : Index) :=
  dx i (A j) x - dx j (A i) x

def laplace (A : Connection) (u : Field) (x : Four) :=
  ∑ i, cov A i (cov A i u) x

def heatOp (A : Connection) (q : ℝ) (F : Four → Form) (u : Field) (x : Four) :=
  laplace A u x + spin q (F x) * u x

variable {A : Connection} {u : Field}

theorem dx_diff (hu : ContDiff ℝ 2 u) (i : Index) : ContDiff ℝ 1 (dx i u) :=
  (hu.fderiv_right (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).clm_apply contDiff_const

theorem commute (hu : ContDiff ℝ 2 u) (i j : Index) (x : Four) :
    dx i (dx j u) x = dx j (dx i u) x := by
  have h (a b : Index) : dx a (dx b u) x =
      fderiv ℝ (fderiv ℝ u) x (unit a) (unit b) := by
    have hd := (hu.fderiv_right (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).differentiable
      one_ne_zero x
    unfold dx
    rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply]
    simp
    rfl
  rw [h,h]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem product {f : Four → ℂ} {x : Four} (hf : DifferentiableAt ℝ f x)
    (hu : DifferentiableAt ℝ u x) (i : Index) :
    dx i (fun y => f y • u y) x = f x • dx i u x + dx i f x • u x := by
  simp only [dx,fderiv_fun_smul hf hu,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply]

theorem commutator (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u)
    (i j : Index) (x : Four) :
    cov A i (cov A j u) x - cov A j (cov A i u) x = curvature A x i j • u x := by
  have hd := hu.differentiable (by norm_num) x
  have e (k l : Index) : dx k (cov A l u) x =
      dx k (dx l u) x + (A l x • dx k u x + dx k (A l) x • u x) := by
    rw [← product (hA l x) hd]
    unfold cov
    exact congrArg (fun L : Four →L[ℝ] SpinMatrix => L (unit k))
      (((dx_diff hu l).differentiable one_ne_zero x).hasFDerivAt.fun_add
        ((hA l x).smul hd).hasFDerivAt).fderiv
  conv_lhs => lhs; rw [cov,e]
  conv_lhs => rhs; rw [cov,e]
  rw [commute hu i j,cov,cov,curvature]
  module

theorem square (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u)
    (q : ℝ) (F : Four → Form) (x : Four)
    (hF : ∀ i j, curvature A x i j = -I * (q:ℂ) * F x i j) :
    contracted (fun i j => cov A i (cov A j u) x) = heatOp A q F u x := by
  rw [QEDLoop.square_at _ (fun i j => curvature A x i j • u x)
    (fun i j _ => commutator hA hu i j x)]
  unfold heatOp laplace twist spin
  simp only [Finset.sum_mul,ite_mul,Matrix.smul_mul,zero_mul,Matrix.mul_smul,hF]

theorem covariance (A B : Connection) {g : Four → ℂ} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hu : DifferentiableAt ℝ u x) (i : Index)
    (h : dx i g x = (A i x-B i x) * g x) :
    cov B i (fun y => g y • u y) x = g x • cov A i u x := by
  rw [cov,cov,product hg hu,h]
  module

theorem vector_kernel (g : Four → ℂ) (K : Four → Four → SpinMatrix)
    (x : Four) (hg : g x ≠ 0) : g x • ((g x)⁻¹ • K x x) = K x x :=
  smul_inv_smul₀ hg _

theorem grade_dx (hu : Differentiable ℝ u) (hz : ∀ x, grade (u x) = 0)
    (i : Index) (x : Four) : grade (dx i u x) = 0 := by
  let L := grade.restrictScalars ℝ
  have he : L ∘ u = fun _ => (0:ℂ) := funext hz
  have hd := (L.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
  rw [he,fderiv_const_apply] at hd
  exact (congrArg (fun f : Four →L[ℝ] ℂ => f (unit i)) hd).symm

theorem grade_cov (A : Connection) (hu : Differentiable ℝ u) (hz : ∀ x, grade (u x) = 0)
    (i : Index) (x : Four) : grade (cov A i u x) = 0 := by
  rw [cov,map_add,grade_dx hu hz,map_smul,hz,smul_zero,add_zero]

theorem grade_laplace (hA : ∀ i, Differentiable ℝ (A i)) (hu : ContDiff ℝ 2 u)
    (hz : ∀ x, grade (u x) = 0) (x : Four) : grade (laplace A u x) = 0 := by
  have hd := hu.differentiable (by norm_num)
  rw [laplace,map_sum]
  refine Finset.sum_eq_zero fun i _ => grade_cov A ?_ (grade_cov A hd hz i) i x
  exact ((dx_diff hu i).differentiable one_ne_zero).add ((hA i).smul hd)

end
end Theory.Axial
