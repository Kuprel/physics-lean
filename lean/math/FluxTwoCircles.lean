import math.FluxMomentPower
import Mathlib.Analysis.Fourier.AddCircle

/-!
# A family of measures supported on two circles

Use a uniform angle on each circle. The power moments of the
radial coordinate are then sums of two geometric sequences. The
different charge waves are orthogonal at every radius.
-/
namespace Theory.Droplet.SingleCoordinate
noncomputable section
set_option autoImplicit false
open MeasureTheory AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def path (s : ℝ) (x : AddCircle (1:ℝ)) : ℂ := Real.sqrt s * AddCircle.fourier 1 x

def shell (s : ℝ) : Measure ℂ := Measure.map (path s) haarAddCircle

def mixture (m : ℕ) (s : ℝ) :=
  shell 1 + ENNReal.ofReal (s^(m+2))⁻¹ • shell s

variable {s : ℝ} {j k : ℕ}

theorem path_cont (s : ℝ) : Continuous (path s) :=
  continuous_const.mul (AddCircle.fourier (T:=1) 1).continuous

theorem shell_integrable {H : Type*} [NormedAddCommGroup H] {f : ℂ → H}
    (c : Continuous f) (s : ℝ) : Integrable f (shell s) := by
  rw [shell,integrable_map_measure c.aestronglyMeasurable (path_cont s).aemeasurable]
  exact (c.comp (path_cont s)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem shell_mass (h : 0 ≤ s) (j : ℕ) : mass (shell s) j = s^j := by
  have c : Continuous (radial j) := by unfold radial; fun_prop
  rw [mass,shell,integral_map (path_cont s).aemeasurable c.aestronglyMeasurable]
  have e (x : AddCircle (1:ℝ)) : radial j (path s x) = s^j := by
    rw [radial,path,norm_mul,AddCircle.fourier_one,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt h]
  simp_rw [e]
  simp

theorem character (j : ℕ) (x : AddCircle (1:ℝ)) : (AddCircle.fourier 1 x)^j = AddCircle.fourier j x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,Nat.cast_succ,AddCircle.fourier_add]

theorem shell_cross (d : j ≠ k) (s : ℝ) :
    (∫ z, conj (z^j) * z^k ∂shell s) = 0 := by
  have c : Continuous (fun z : ℂ => conj (z^j) * z^k) := by fun_prop
  rw [shell,integral_map (path_cont s).aemeasurable c.aestronglyMeasurable]
  have e (x : AddCircle (1:ℝ)) : conj (path s x ^ j) * path s x ^ k =
      conj ((Real.sqrt s:ℂ)^j) * (Real.sqrt s:ℂ)^k * AddCircle.fourier (-(j:ℤ)+k) x := by
    rw [path,mul_pow,mul_pow,character,character,AddCircle.fourier_add,AddCircle.fourier_neg,map_mul]
    ring
  have ne : -(j:ℤ)+k ≠ 0 := by omega
  simp_rw [e]
  rw [integral_const_mul,integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
    (AddCircle.fourier_add_half_inv_index ne one_pos),mul_zero]

theorem mixture_cross (d : j ≠ k) (m : ℕ) (s : ℝ) :
    (∫ z, conj (z^j) * z^k ∂mixture m s) = 0 := by
  have c : Continuous (fun z : ℂ => conj (z^j) * z^k) := by fun_prop
  rw [mixture,integral_add_measure (shell_integrable c 1)
    ((shell_integrable c s).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    shell_cross d,shell_cross d,smul_zero,add_zero]

theorem mixture_mass (h : 0 < s) (m j : ℕ) :
    mass (mixture m s) j = 1 + (s^(m+2))⁻¹ * s^j := by
  have c : Continuous (radial j) := by unfold radial; fun_prop
  rw [mass,mixture,integral_add_measure (shell_integrable c 1)
    ((shell_integrable c s).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  change mass (shell 1) j + _ * mass (shell s) j = _
  rw [shell_mass one_pos.le,shell_mass h.le,one_pow]

theorem mixture_state (h : 0 < s) (m j : ℕ) : State (mixture m s) j := by
  have c : Continuous (radial j) := by unfold radial; fun_prop
  refine ⟨(shell_integrable c 1).add_measure
    ((shell_integrable c s).smul_measure ENNReal.ofReal_ne_top),?_⟩
  rw [mixture_mass h]
  positivity

end
end Theory.Droplet.SingleCoordinate
