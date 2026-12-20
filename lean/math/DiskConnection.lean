import math.DiskPotential
import math.DiskMean

/-!
# First moment and angular one-form for the disk

We compute the integral against every holomorphic test continuous
on the closed disk. The first moment fixes the one-form including
its normalization. Our angle orientation gives a positive coefficient
of dφ and the global angle is φ − t.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric
open Real (pi)
open scoped ComplexConjugate

def tested (f : ℂ → ℂ) (x : ℂ) (y : ℝ) :=
  pi⁻¹ • ∫ z in ball 0 1, kernel x y z • f z

def connection (x : ℂ) (y : ℝ) :=
  (y^2)⁻¹ • tested (fun z => x - z) x y

def oneForm (x : ℂ) (y : ℝ) (v : ℂ) := (conj (connection x y) * v).im

variable {x : ℂ} {y A B : ℝ} {f : ℂ → ℂ}

theorem test_integrable (x : ℂ) (hy : 0 < y) (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn (fun z => kernel x y z • f z) (ball 0 1) :=
  (((kernel_cont x hy).continuousOn.smul hf).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem Chart.mean (p : Chart x y A B) (hy : 0 < y)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    tested f x y = (A/(A+B)) • f ((1+B)⁻¹ • x) := by
  obtain ⟨a,ha,h,q⟩ := p.center
  have hB := p.posB
  have e : (1+B)⁻¹ • x = a := by
    rw [h, ← Complex.real_smul, inv_smul_smul₀ (by positivity : 1+B ≠ 0)]
  have hm : DifferentiableOn ℂ (move a) (ball 0 1) :=
    fun w hw => (move_deriv ha (by simpa using hw)).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ (fun w => f (move a w) - f a) (ball 0 1) :=
    (hf.comp hm (move_bij ha).mapsTo).sub_const _
  have g : (∫ z in ball 0 1, kernel x y z • (f z - f a)) = 0 := by
    rw [move_smul_integral ha]
    refine Eq.trans ?_ (radial_zero (fun r => A*B/(A*r^2+B)^2) hd (by simp [move,denom]))
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    simp only [smul_smul, jac_kernel p h q ha (show ‖w‖ < 1 by simpa using hw)]
  have hi := test_integrable x hy hc
  have hi' := test_integrable x hy (f := fun _ => f a) continuousOn_const
  simp_rw [smul_sub] at g
  rw [integral_sub hi hi', integral_smul_const] at g
  rw [tested, sub_eq_zero.mp g, smul_smul, ← black_integral, p.potential, e]

theorem Chart.connection_eq (p : Chart x y A B) (hy : 0 < y) :
    connection x y = (((1+B)*(A+B))⁻¹ : ℝ) • x := by
  have hA := p.posA
  have hB := p.posB
  rw [connection, p.mean hy (by fun_prop) (by fun_prop), p.height,
    show x - (1+B)⁻¹ • x = (1-(1+B)⁻¹) • x by rw [sub_smul, one_smul], smul_smul, smul_smul]
  congr 1
  field_simp
  ring

theorem Chart.oneForm_eq (p : Chart x y A B) (hy : 0 < y) (v : ℂ) :
    oneForm x y v = (conj x * v).im / ((1+B)*(A+B)) := by
  rw [oneForm, p.connection_eq hy, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_assoc, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    div_eq_mul_inv, mul_comm]

theorem Chart.radial_zero (p : Chart x y A B) (hy : 0 < y) :
    oneForm x y x = 0 := by
  rw [p.oneForm_eq hy, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, zero_div]

theorem Chart.angular_eq (p : Chart x y A B) (hy : 0 < y) :
    oneForm x y (Complex.I * x) = (1-A)/(A+B) := by
  rw [p.oneForm_eq hy, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.I_mul_im, Complex.ofReal_re, Complex.normSq_eq_norm_sq, p.planar]
  have hA := p.posA
  have hB := p.posB
  field_simp

end
end Theory.Droplet
