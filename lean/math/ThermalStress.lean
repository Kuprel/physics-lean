import math.ThermalWaves

/-!
# Local stress of a chiral one-particle packet

Take the imaginary part of the separation derivative of the one-body
kernel. The constant offset includes the vacuum and the spectator
occupations. The two-point function retains phases between modes.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Real Finset
open Complex (I)
open scoped ContDiff ComplexConjugate

variable {d : ℕ}

def value (v : Vector d) (x : ℝ) := ∑ j, v j * phase (frequency j.val) x

def kernel (v : Vector d) (x δ : ℝ) :=
  conj (value v (x+δ/2)) * value v (x-δ/2)

def stress (z : ℝ) (v : Vector d) (x : ℝ) := z + (deriv (kernel v x) 0).im

theorem translate (z t : ℝ) (v : Vector d) (x : ℝ) :
    value (evolve z t v) x = phase z t * value v (t+x) := by
  rw [value,value,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [evolve,phase_add,add_time]
  ring

theorem transport (z t : ℝ) (v : Vector d) (x : ℝ) :
    stress z (evolve z t v) x = stress z v (t+x) := by
  have f : kernel (evolve z t v) x = kernel v (t+x) := by
    funext δ
    rw [kernel,kernel,translate,translate,map_mul,mul_mul_mul_comm,cancel,one_mul,
      add_assoc,add_sub_assoc]
  rw [stress,stress,f]

def beat (v : Vector d) (i j : Fin d) (x : ℝ) :=
  conj (v i) * v j * phase (frequency j.val - frequency i.val) x

def pairWeight (i j : Fin d) := (frequency i.val + frequency j.val) / 2

def current (v : Vector d) (x : ℝ) := ∑ i, ∑ j, (pairWeight i j:ℂ) * beat v i j x

theorem split_kernel (v : Vector d) (x δ : ℝ) :
    kernel v x δ = ∑ i, ∑ j, beat v i j x * phase (-pairWeight i j) δ := by
  simp only [kernel,value,map_sum,map_mul,sum_mul,mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [beat,reverse_phase,phase,phase,phase,phase,pairWeight]
  push_cast
  rw [mul_mul_mul_comm,← Complex.exp_add,mul_assoc (conj (v i) * _),← Complex.exp_add]
  congr 2
  ring

theorem split_derivative (v : Vector d) (x : ℝ) :
    HasDerivAt (kernel v x) (current v x * I) 0 := by
  rw [show kernel v x = _ from funext (split_kernel v x),current,sum_mul]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  rw [sum_mul]
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  apply ((phase_d (-pairWeight i j) 0).const_mul (beat v i j x)).congr_deriv
  simp only [phase,Complex.ofReal_zero,Complex.ofReal_neg,mul_zero,Complex.exp_zero]
  ring

theorem stress_eq (z : ℝ) (v : Vector d) (x : ℝ) :
    stress z v x = z + (current v x).re := by
  rw [stress,(split_derivative v x).deriv,Complex.mul_I_im]

theorem smooth (z : ℝ) (v : Vector d) : ContDiff ℝ ∞ (stress z v) := by
  rw [show stress z v = _ from funext (stress_eq z v)]
  apply contDiff_const.add
  apply Complex.reCLM.contDiff.comp
  have cast : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  unfold current beat phase
  fun_prop

theorem beat_periodic (v : Vector d) (i j : Fin d) :
    Function.Periodic (beat v i j) (2*π) := by
  intro x
  have h : phase (frequency j.val - frequency i.val) (2*π) = 1 := by
    rw [phase,frequency,frequency]
    convert Complex.exp_int_mul_two_pi_mul_I ((i.val:ℤ) - (j.val:ℤ)) using 2
    push_cast
    ring
  rw [beat,add_time,h,mul_one,beat]

theorem periodic (z : ℝ) (v : Vector d) : Function.Periodic (stress z v) (2*π) := by
  intro x
  simp only [stress_eq,current,beat_periodic v _ _ x]

end
end Theory.ThermalCircle.Wave
