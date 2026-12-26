import Mathlib
import math.Irreducible

/-!
# Spin-half Fermi sphere and zero-temperature equation of state

The continuum phase-space measure has one state per spin per
(2πℏ)³. With both spin states occupied, the radial distribution
conditional on the filled sphere is 3 x² dx for x = p / p_F.
-/
namespace Theory.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

abbrev Momentum := EuclideanSpace ℝ (Fin 3)

def count (ℏ p : ℝ) :=
  2 * (volume (Metric.closedBall (0:Momentum) p)).toReal / (2*π*ℏ)^3

def pF (ℏ n : ℝ) := ℏ * (3 * π^2 * n) ^ (1/3:ℝ)

def energy (m p : ℝ) := p^2 / (2*m)

theorem count_eq (ℏ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    count ℏ p = p^3 / (3*π^2*ℏ^3) := by
  rw [count,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (by positivity)]
  by_cases hh : ℏ = 0
  · simp [hh]
  field_simp
  ring

theorem pF_pos {ℏ n : ℝ} (hh : 0 < ℏ) (hn : 0 < n) : 0 < pF ℏ n := by
  unfold pF
  positivity

theorem count_iff {ℏ n p : ℝ} (hh : 0 < ℏ) (hn : 0 < n) (hp : 0 ≤ p) :
    count ℏ p = n ↔ p = pF ℏ n := by
  have he : (pF ℏ n)^3 = n * (3*π^2*ℏ^3) := by
    rw [pF,mul_pow,one_div,← Nat.cast_ofNat (R := ℝ) (n := 3),
      Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    ring
  rw [count_eq ℏ hp,div_eq_iff (by positivity),← he]
  constructor
  · intro h
    have hr := congrArg (fun a : ℝ => a ^ ((3:ℕ):ℝ)⁻¹) h
    rwa [Real.pow_rpow_inv_natCast hp (by decide),Real.pow_rpow_inv_natCast
      (pF_pos hh hn).le (by decide)] at hr
  · exact fun h => by rw [h]

theorem radial_count {ℏ n : ℝ} (hh : 0 < ℏ) (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    count ℏ (pF ℏ n * x) = n * x^3 := by
  have hp := pF_pos hh hn
  have he := (count_iff hh hn hp.le).mpr rfl
  rw [count_eq _ hp.le] at he
  rw [count_eq _ (mul_nonneg hp.le hx),mul_pow,mul_div_right_comm,he]

theorem radial_distribution {ℏ n : ℝ} (hh : 0 < ℏ) (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    count ℏ (pF ℏ n * x) = n * ∫ y in (0:ℝ)..x, 3*y^2 := by
  rw [radial_count hh hn hx,intervalIntegral.integral_const_mul,integral_pow]
  congr 1
  norm_num
  ring

/-- Isotropic momentum flux, with the radial density 3 x² and angular mean 1/3. -/
def pressure (n p : ℝ) (speed : ℝ → ℝ) :=
  n * ∫ x in (0:ℝ)..1, (3*x^2) * (p*x * speed (p*x) / 3)

theorem cold_energy (m p : ℝ) :
    (∫ x in (0:ℝ)..1, (3*x^2) * energy m (p*x)) = 3/5 * energy m p := by
  have he (x : ℝ) : (3*x^2) * energy m (p*x) = 3 * energy m p * x^4 := by unfold energy; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem cold_pressure (n p m : ℝ) :
    pressure n p (fun q => q/m) = 2/5*n*energy m p := by
  have he (x : ℝ) : 3*x^2 * (p*x*(p*x/m)/3) = (p^2/m) * x^4 := by ring
  unfold pressure
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,integral_pow,energy]
  norm_num
  ring


end
end Theory.FermiGas
