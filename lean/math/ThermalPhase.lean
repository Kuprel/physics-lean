import math.ThermalInterference
import math.ThermalPure

/-!
# Equal charges with different time-dependent metric coefficients

Two normalized packets have the same mode probabilities and opposite
relative signs. Their angular mean is identical. The coefficient g_tt
distinguishes them at every radial position in the fixed Bondi chart.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Real Finset AdSCylinder

def bright : Vector 2 := pair 0 1 (3/5) (4/5)
def dark : Vector 2 := pair 0 1 (3/5) (-4/5)

theorem phase_only : normSq bright = 1 ∧ normSq dark = 1 ∧
    ∀ i, ‖bright i‖ = ‖dark i‖ := by
  have h : (0:Fin 2) ≠ 1 := by decide
  rw [bright,dark,pair_norm h,pair_norm h]
  norm_num [norm_div,norm_neg,pair]

theorem charges_equal (w : ℝ) : energyMean w bright = energyMean w dark := by
  simp only [energyMean,phase_only.2.2]

theorem samples (w : ℝ) :
    stress w bright 0 = w + 21/10 ∧
    stress w dark 0 = w + 9/50 ∧
    stress w bright π = w + 9/50 := by
  have h : (0:Fin 2) ≠ 1 := by decide
  have p : phase (frequency (1:Fin 2).val - frequency (0:Fin 2).val) π = -1 := by
    rw [phase,show frequency (1:Fin 2).val - frequency (0:Fin 2).val = 1 by
      norm_num [frequency],Complex.ofReal_one,
      show -(1:ℂ)*Complex.I*π = -((π:ℂ)*Complex.I) by ring,
      Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have u : phase (frequency (1:Fin 2).val - frequency (0:Fin 2).val) 0 = 1 := by simp [phase]
  simp only [bright,dark,interference h,p,u]
  norm_num [frequency,norm_div,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.normSq_apply]

variable {d : ℕ}

def timeSignal (L G z w : ℝ) (a : Vector d) (b : Vector 2) (q t : ℝ) :=
  metric L (observation L G z w a b) t q 0 0 0

theorem time_signal (L G z w : ℝ) (a : Vector d) (b : Vector 2) (q t : ℝ) :
    timeSignal L G z w a b q t =
      L^2 * (2*(4*G/L * (stress w b t + stress z a t)) - exp q ^ 2) := by
  simp [timeSignal,metric,observation,transport,AdSGravity.bulk,AdSGravity.metric,BTZ.metric]
  ring_nf
  simp

theorem contrast {L : ℝ} (hL : L ≠ 0) (G z w : ℝ) (i : Fin d) (q : ℝ) :
    timeSignal L G z w (basis i) bright q 0 - timeSignal L G z w (basis i) dark q 0 =
      384/25 * L * G ∧
    timeSignal L G z w (basis i) bright q π = timeSignal L G z w (basis i) dark q 0 := by
  obtain ⟨r,s,t⟩ := samples w
  simp only [time_signal,constant,r,s,t,and_true]
  field_simp
  ring

end
end Theory.ThermalCircle.Wave
