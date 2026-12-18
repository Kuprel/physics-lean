import math.AdSSymmetry

/-!
# Integrable boundary charges on the circle

Use the complexified Fourier basis exp(i n x). Real and imaginary
parts are the charges for the corresponding real vector fields.
-/
namespace Theory.CylinderModes
noncomputable section
open Real MeasureTheory Set
open Complex (I)
open scoped Topology ContDiff BoundedContinuousFunction

def mode (n : ℤ) (x : ℝ) : ℂ := Complex.exp ((n:ℂ)*I*x)
def kr (n : ℤ) : ℂ := if n = 0 then 1 else 0

theorem periodic (n : ℤ) : Function.Periodic (mode n) (2*π) := by
  intro x
  rw [mode,mode,Complex.ofReal_add,mul_add,Complex.exp_add]
  have e : (n:ℂ)*I*((2*π:ℝ):ℂ) = n*(2*(π:ℂ)*I) := by push_cast; ring
  rw [e,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem unit (n : ℤ) (x : ℝ) : ‖mode n x‖ = 1 := by
  simp [mode,Complex.norm_exp,Complex.mul_re]

theorem zero (n : ℤ) : mode n 0 = 1 := by simp [mode]

theorem full (n : ℤ) : mode n (2*π) = 1 := by simpa [zero] using periodic n 0

theorem mode_add (m n : ℤ) (x : ℝ) : mode (m+n) x = mode m x * mode n x := by
  rw [mode,mode,mode,Int.cast_add,add_mul,add_mul,Complex.exp_add]

theorem cmode (n : ℤ) : Continuous (mode n) := by unfold mode; fun_prop

theorem diff (n : ℤ) (x : ℝ) : HasDerivAt (mode n) (n*I*mode n x) x := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
  simpa only [mul_one, mode, mul_comm (Complex.exp _)] using! (h.const_mul ((n:ℂ)*I)).cexp

theorem third (n : ℤ) :
    deriv (deriv (deriv (mode n))) = fun x => (n*I)^3*mode n x := by
  have h := funext fun x => (diff n x).deriv
  rw [h,funext fun x => ((diff n x).const_mul ((n:ℂ)*I)).deriv]
  funext x
  rw [(((diff n x).const_mul ((n:ℂ)*I)).const_mul ((n:ℂ)*I)).deriv]
  ring

def avg (f : ℝ → ℂ) := (∫ x in (0:ℝ)..2*π, f x)/(2*(π:ℂ))

theorem avg_mode (n : ℤ) : avg (mode n) = kr n := by
  by_cases h : n = 0
  · subst n
    simp [avg,kr,mode,Complex.real_smul]
  have hn : (n:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2*π) (f := mode n) (fun x _ => diff n x)
    ((continuous_const.mul (cmode n)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,full,zero,sub_self] at e
  simp [avg,kr,h,(mul_eq_zero.mp e).resolve_left hn]

def charge (m : ℤ) (T : ℝ → ℂ) := avg (fun x => mode m x * T x)

theorem add (m : ℤ) {T U : ℝ → ℂ} (ht : Continuous T) (hu : Continuous U) :
    charge m (T+U) = charge m T + charge m U := by
  simp only [charge,avg,Pi.add_apply,mul_add]
  rw [intervalIntegral.integral_add (f := fun x => mode m x*T x) (g := fun x => mode m x*U x)
    (((cmode m).mul ht).intervalIntegrable _ _)
    (((cmode m).mul hu).intervalIntegrable _ _),add_div]

theorem scale (m : ℤ) (z : ℂ) (T : ℝ → ℂ) :
    charge m (z • T) = z * charge m T := by
  simp only [charge,avg,Pi.smul_apply,smul_eq_mul,mul_left_comm _ z]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem constant (m : ℤ) (z : ℂ) : charge m (fun _ => z) = z*kr m := by
  rw [← avg_mode,charge,avg,avg,intervalIntegral.integral_mul_const]
  ring

def functional (m : ℤ) : (ℝ →ᵇ ℂ) →ₗ[ℂ] ℂ where
  toFun T := charge m T
  map_add' T U := add m T.continuous U.continuous
  map_smul' z T := scale m z T

/-- The one-form extends to the uniform norm even before imposing the
smoothness and periodicity of the Brown–York data. -/
def integralCharge (m : ℤ) : (ℝ →ᵇ ℂ) →L[ℂ] ℂ :=
  (functional m).mkContinuous 1 (by
    intro T
    have b := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 2*π) (f := fun x => mode m x * T x) (C := ‖T‖)
      (fun x _ => by rw [norm_mul,unit,one_mul]; exact T.norm_coe_le_norm x)
    change ‖charge m T‖ ≤ _
    rw [charge,avg,norm_div,one_mul,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
      Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    simpa using b)

/-- Exactness of the charge variation on field space. -/
theorem integrable (m : ℤ) (T : ℝ →ᵇ ℂ) :
    HasFDerivAt (𝕜 := ℂ) (fun S : ℝ →ᵇ ℂ => charge m S) (integralCharge m) T :=
  (integralCharge m).hasFDerivAt

end
end Theory.CylinderModes
