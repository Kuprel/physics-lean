import math.BMNSphereIntegral

/-!
# The classical interaction of two oppositely moving waves
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real Filter Topology

/-- The three coefficients of a homogeneous quadratic in the two actions. -/
structure Symbol where
  left : ℝ
  mixed : ℝ
  right : ℝ

def Symbol.value (K : Symbol) (a b : ℝ) := K.left*a^2 + K.mixed*a*b + K.right*b^2

def interaction (x : ℝ) : Symbol := ⟨-x/(2*(1+x)),-2*x,-x/(2*(1+x))⟩

def totalEnergy (p : Pair) (g : ℝ) (n : ℕ) (t : ℝ) :=
  curveEnergy (moving p (frequency g n) n t) g

theorem free_energy {g : ℝ} (hg : 0 ≤ g) {n : ℕ} (hn : 0 < n) (p : Pair) (t : ℝ) :
    totalEnergy p g n t 0 = frequency g n * p.total := by
  unfold totalEnergy curveEnergy
  simp_rw [at_zero,waves (frequency_pos hg n),oscillator hg]
  have h := polynomial_mean hn p (frequency g n * p.total) (frequency g n)⁻¹ 0
  simpa only [zero_mul,add_zero,mul_zero,div_eq_inv_mul] using h

theorem average_symbol {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) (p : Pair) :
    mean (fun σ => x/(2*(1+x)) *
      (-(2+x)*p.total^2-p.total*p.pattern n σ+p.pattern n σ^2) + x/2*p.imbalance^2) =
      (interaction x).value (p.a^2) (p.b^2) := by
  let A := x/(2*(1+x)) * (-(2+x)*p.total^2) + x/2*p.imbalance^2
  let B := -x/(2*(1+x))*p.total
  let C := x/(2*(1+x))
  have e (s : ℝ) : x/(2*(1+x)) * (-(2+x)*p.total^2-p.total*s+s^2) + x/2*p.imbalance^2 =
      A+B*s+C*s^2 := by unfold A B C; ring
  simp_rw [e,polynomial_mean hn]
  unfold A C interaction Symbol.value Pair.total Pair.imbalance
  field_simp
  ring

theorem total_deriv {g : ℝ} (hg : 0 ≤ g) {n : ℕ} (hn : 0 < n) (p : Pair) (t : ℝ) :
    HasDerivAt (totalEnergy p g n t)
      ((interaction (g*(n:ℝ)^2)).value (p.a^2) (p.b^2)) 0 := by
  apply (pair_deriv (frequency_pos hg n) p g n t).congr_deriv
  simp_rw [waves (frequency_pos hg n),curvature_symbol hg]
  exact average_symbol (by positivity) hn p

theorem integrated_limit {g : ℝ} (hg : 0 ≤ g) {n : ℕ} (hn : 0 < n) (p : Pair) (t : ℝ) :
    Tendsto (fun J : ℝ => J*(totalEnergy p g n t (1/J) - frequency g n * p.total)) atTop
      (𝓝 ((interaction (g*(n:ℝ)^2)).value (p.a^2) (p.b^2))) := by
  simpa [Function.comp_def,free_energy hg hn,one_div] using
    (total_deriv hg hn p t).tendsto_slope_zero_right.comp
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

end
end Theory.PlaneWave.Sphere
