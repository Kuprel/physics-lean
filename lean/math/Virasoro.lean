import math.CylinderModes

/-!
# Virasoro brackets from the coadjoint variation

The Hamiltonian convention is {Qₘ,Qₙ} = δₙ Qₘ. Keep the factor i
explicit when using the complex Fourier basis.
-/
namespace Theory.CylinderModes
noncomputable section
open Real MeasureTheory Set
open Complex (I)
open scoped Topology ContDiff

structure Regular (T : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ T
  repeats : Function.Periodic T (2*π)

def ward (c : ℝ) (X T : ℝ → ℂ) (x : ℝ) :=
  X x * deriv T x + 2 * deriv X x * T x - (c:ℂ)/12 * deriv (deriv (deriv X)) x

def bracket (c : ℝ) (T : ℝ → ℂ) (m n : ℤ) := charge m (ward c (mode n) T)

variable {T : ℝ → ℂ}

theorem periodic_mean (h : Regular T) (n : ℤ) :
    avg (fun x => n*I*mode n x * T x + mode n x * deriv T x) = 0 := by
  have ha : ∀ x ∈ uIcc (0:ℝ) (2*π), HasDerivAt (fun y => mode n y * T y)
      (n*I*mode n x * T x + mode n x * deriv T x) x :=
    fun x _ => (diff n x).mul ((h.smooth.differentiable (by simp)) x).hasDerivAt
  have hc : Continuous (fun x => n*I*mode n x * T x + mode n x * deriv T x) := by
    have := h.smooth.continuous
    have hd := h.smooth.continuous_deriv (by simp)
    have hm := cmode n
    fun_prop
  have hv : T (2*π) = T 0 := by simpa using h.repeats 0
  rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt ha (hc.intervalIntegrable _ _),
    full,zero,hv,sub_self,zero_div]

theorem split_avg {F G : ℝ → ℂ} (h : Continuous F) (g : Continuous G) :
    avg (fun x => F x + G x) = avg F + avg G := by
  rw [avg,avg,avg,intervalIntegral.integral_add (h.intervalIntegrable _ _)
    (g.intervalIntegrable _ _),add_div]

theorem scale_avg (a : ℂ) (f : ℝ → ℂ) :
    avg (fun x => a*f x) = a * avg f := by
  rw [avg,avg,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem local_bracket (c : ℝ) (T : ℝ → ℂ) (m n : ℤ) (x : ℝ) :
    I * (mode m x * ward c (mode n) T x) =
      I * (((m+n:ℤ):ℂ)*I * mode (m+n) x * T x + mode (m+n) x * deriv T x) +
      (((m:ℂ)-n) * (mode (m+n) x * T x) + (-((c:ℂ)/12)*n^3) * mode (m+n) x) := by
  rw [ward,third,(diff n x).deriv,Int.cast_add,mode_add]
  ring_nf
  simp [Complex.I_sq]
  ring

def central (c : ℝ) (m n : ℤ) : ℂ := (c:ℂ)/12*m^3*kr (m+n)

theorem virasoro (c : ℝ) (h : Regular T) (m n : ℤ) :
    I * bracket c T m n =
      ((m:ℂ)-n) * charge (m+n) T + central c m n := by
  have hm := cmode (m+n)
  have ht := h.smooth.continuous
  have hd := h.smooth.continuous_deriv (by simp)
  rw [bracket,charge,← scale_avg,funext (local_bracket c T m n),
    split_avg (by fun_prop) (by fun_prop),split_avg (by fun_prop) (by fun_prop),
    scale_avg,scale_avg,scale_avg,periodic_mean h,avg_mode,charge,central]
  by_cases e : m+n = 0
  · have eq : n = -m := by omega
    rw [eq,Int.cast_neg]
    ring
  · simp [kr,e]

theorem antisymmetric (c : ℝ) (h : Regular T) (m n : ℤ) :
    bracket c T m n = -bracket c T n m := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_neg,virasoro c h,virasoro c h,central,central,add_comm n m]
  by_cases e : m+n = 0
  · rw [show n = -m by omega,Int.cast_neg]
    ring
  · simp only [kr,ite_eq_right e]; ring

/-- In a nested bracket only the noncentral coefficient acts. -/
theorem jacobi (c : ℝ) (h : Regular T) (m n p : ℤ) :
    ((m:ℂ)-n) * bracket c T (m+n) p + ((n:ℂ)-p) * bracket c T (n+p) m +
      ((p:ℂ)-m) * bracket c T (p+m) n = 0 := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_zero,mul_add,mul_add,mul_left_comm I,mul_left_comm I ((n:ℂ)-p),
    mul_left_comm I ((p:ℂ)-m),virasoro c h,virasoro c h,virasoro c h]
  simp only [central,show n+p+m = m+n+p by omega,show p+m+n = m+n+p by omega,Int.cast_add]
  by_cases e : m+n+p = 0
  · have ep : (p:ℂ) = -(m:ℂ)-n := by exact_mod_cast (show p = -m-n by omega)
    rw [ep]
    ring
  · simp only [kr,ite_eq_right e]; ring

def shifted (c : ℝ) (m : ℤ) (T : ℝ → ℂ) := charge m T + (c:ℂ)/24*kr m

theorem standard (c : ℝ) (h : Regular T) (m n : ℤ) :
    I * bracket c T m n =
      ((m:ℂ)-n) * shifted c (m+n) T + c/12*((m:ℂ)^3-m)*kr (m+n) := by
  rw [virasoro c h,shifted,central]
  by_cases e : m+n = 0
  · rw [show n = -m by omega,Int.cast_neg]
    ring
  · simp [kr,e]

end
end Theory.CylinderModes
