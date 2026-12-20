import math.BMNError
import math.BMNString

/-!
# The expansion variable shared by the two calculations
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real Filter Topology

/-- g is the rescaled 't Hooft coupling λ/J². -/
def factor (J : ℕ) := (J:ℝ)^2/(16*π^2)
def firstCoeff (J n : ℕ) := (J:ℝ)^2/π^2 * sin (angle J n)^2
def secondCoeff (J n : ℕ) :=
  -firstCoeff J n ^ 2 * (1/4 + cos (angle J n)^2/((J:ℝ)+1))

def quadratic (J n : ℕ) (g : ℝ) := g*firstCoeff J n + g^2*secondCoeff J n

theorem chain_coupling {J : ℕ} (hJ : 0 < J) (lam : ℝ) :
    factor J * (lam/(J:ℝ)^2) = lam/(16*π^2) := by
  unfold factor
  field_simp

/-- The identification R⁴/α'² = λ is an input. The leading longitudinal
momentum J/R² is used only in the plane-wave limit. -/
theorem string_coupling {J : ℕ} {R slope lam : ℝ} (hJ : 0 < J)
    (hr : 0 < R) (hs : 0 < slope) (dictionary : R^4/slope^2 = lam) :
    1/(slope*((J:ℝ)/R^2))^2 = lam/(J:ℝ)^2 := by
  rw [← dictionary]
  field_simp

theorem rescale_action {s : ℝ} (hs : 0 < s) (x t r d e : ℝ) :
    lagrangian 1 x t (r/s) d (e/s) = lagrangian (1/s^2) x t r d e := by
  unfold lagrangian wave
  field_simp
  ring

theorem factor_pos {J : ℕ} (hJ : 0 < J) : 0 < factor J := by
  unfold factor
  positivity

theorem normalize (J n : ℕ) (g : ℝ) :
    prediction J n (factor J * g) = quadratic J n g := by
  unfold prediction quadratic factor eigen shift firstCoeff secondCoeff
  unfold firstCoeff
  ring

def Actual (J : ℕ) (g a : ℝ) := TraceEnergy J (factor J * g) a

def window (J n : ℕ) := width J n / factor J
def constant (J n : ℕ) := errorFactor J n * factor J ^ 3

theorem window_pos {J n : ℕ} (hJ : 2 ≤ J) (h : 2*n ≤ J) : 0 < window J n :=
  div_pos (width_pos h) (factor_pos (by omega))

theorem actual_bound {J n : ℕ} (hJ : 2 ≤ J) (h : 2*n ≤ J) {g : ℝ}
    (hg : |g| ≤ window J n) :
    ∃ a, Actual J g a ∧ |a - quadratic J n g| ≤ constant J n * |g|^3 := by
  have p : 0 < factor J := factor_pos (by omega)
  have t : |factor J * g| ≤ width J n := by
    rw [abs_mul,abs_of_pos p,mul_comm]
    exact (le_div_iff₀ p).mp hg
  obtain ⟨a,ha,e⟩ := energy_interval hJ h t
  refine ⟨a,ha,?_⟩
  rw [normalize,abs_mul,abs_of_pos p,mul_pow,← mul_assoc] at e
  exact e

end
end Theory.PlaneWave
