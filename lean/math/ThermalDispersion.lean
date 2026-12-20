import math.ThermalInterference

/-!
# Hearing energy differences in the stress

Keep the spatial modes and allow an arbitrary diagonal Hamiltonian.
A two-mode packet with relative phase i reads out the sine of an
energy difference. Its derivative fixes the signed difference.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Complex (I)
open scoped ComplexConjugate

variable {d : ℕ} {i j : Fin d}

def run (H : Fin d → ℝ) (t : ℝ) (a : Vector d) : Vector d :=
  fun r => phase (H r) t * a r

theorem run_zero (H : Fin d → ℝ) (a : Vector d) : run H 0 a = a := by
  ext r
  simp [run,phase]

theorem run_pair (H : Fin d → ℝ) (i j : Fin d) (a b : ℂ) (t : ℝ) :
    run H t (pair i j a b) =
      pair i j (phase (H i) t * a) (phase (H j) t * b) := by
  funext r
  simp only [run,pair,mul_add,mul_ite,mul_zero]
  split_ifs <;> simp_all

theorem on_axis (h : i ≠ j) (H : Fin d → ℝ) (z t : ℝ) (a b : ℂ) :
    stress z (run H t (pair i j a b)) 0 =
      z + (frequency i.val * ‖a‖^2 + frequency j.val * ‖b‖^2 +
        (frequency i.val + frequency j.val) * (conj a * b * phase (H j - H i) t).re) := by
  rw [run_pair,interference h,norm_mul,norm_mul,norm_phase,norm_phase,one_mul,one_mul,
    map_mul,reverse_phase,show phase (frequency j.val-frequency i.val) 0 = 1 by simp [phase],
    mul_one,sub_eq_neg_add,phase_add]
  congr 4
  ring

def clock (i j : Fin d) := pair i j (3/5) (I * (4/5))

theorem clock_norm (h : i ≠ j) : normSq (clock i j) = 1 := by
  rw [clock,pair_norm h]
  norm_num [norm_mul,norm_div]

theorem phase_slope (u : ℝ) : HasDerivAt (fun t => (phase u t).im) (-u) 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (phase_d u 0)
  simpa [Function.comp_def,phase,Complex.mul_I_im] using h

theorem read_clock {a b : ℝ}
    (h : ∀ t, (conj (3/5:ℂ) * (I*(4/5)) * phase a t).re =
      (conj (3/5:ℂ) * (I*(4/5)) * phase b t).re) : a = b := by
  have q (x : ℂ) : (conj (3/5:ℂ) * (I*(4/5)) * x).re = 12/25 * (-x.im) := by
    rw [show conj (3/5:ℂ) * (I*(4/5)) * x = (↑(12/25:ℝ):ℂ) * (I*x) by
      push_cast; simp only [map_div₀,map_ofNat]; ring,
      Complex.re_ofReal_mul,Complex.I_mul_re]
  have k : (fun t => (phase a t).im) = fun t => (phase b t).im := by
    funext t
    have f := h t
    rw [q,q] at f
    linarith
  have r := phase_slope a
  rw [k] at r
  exact neg_injective (r.unique (phase_slope b))

theorem signed_gap (h : i ≠ j) (H : Fin d → ℝ) (z : ℝ)
    (f : ∀ t, stress z (run H t (clock i j)) 0 = stress z (clock i j) t) :
    H j - H i = frequency j.val - frequency i.val := by
  apply read_clock
  intro t
  have g := f t
  rw [clock,on_axis h,interference h] at g
  exact mul_left_cancel₀ (by unfold frequency; positivity :
    frequency i.val + frequency j.val ≠ 0) (add_left_cancel (add_left_cancel g))

end
end Theory.ThermalCircle.Wave
