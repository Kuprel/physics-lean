import math.BornSolution

/-!
# Outgoing spherical waves and their far-field coefficient
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

variable {n : Three}

theorem ratio (hn : ‖n‖ = 1) (y : Three) :
    Tendsto (fun r : ℝ => ‖r • n - y‖/r) atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => ‖n - r⁻¹ • y‖) atTop (𝓝 1) := by
    simpa [hn] using
      ((tendsto_const_nhds (x := n)).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := y)))).norm
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he : n - r⁻¹ • y = r⁻¹ • (r • n - y) := by
    rw [smul_sub,inv_smul_smul₀ hr.ne']
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem phase_shift (hn : ‖n‖ = 1) (y : Three) :
    Tendsto (fun r : ℝ => ‖r • n - y‖ - r) atTop (𝓝 (-⟪n,y⟫_ℝ)) := by
  have ht := ((tendsto_const_nhds (x := -2 * ⟪n,y⟫_ℝ)).add
    ((tendsto_const_nhds (x := ‖y‖^2)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))).div
    ((ratio hn y).add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
  rw [show (-2 * ⟪n,y⟫_ℝ + ‖y‖^2 * 0)/(1+1) = -⟪n,y⟫_ℝ by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he := norm_sub_sq_real (r • n) y
  rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg hr.le,hn,mul_one] at he
  dsimp
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith

def extract (p r : ℝ) := (r : ℂ) * exp (↑(-(p*r)) * I)

theorem pointwise (hn : ‖n‖ = 1) (p : ℝ) (y : Three) :
    Tendsto (fun r : ℝ => extract p r * green p (r • n - y))
      atTop (𝓝 (plane ((-p) • n) y)) := by
  have ht := (continuous_ofReal.continuousAt.tendsto.comp
    ((ratio hn y).inv₀ one_ne_zero)).mul
    ((continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := p)).mul (phase_shift hn y))).mul
        (tendsto_const_nhds (x := I))).cexp
  change Tendsto _ _ (𝓝 (exp (↑⟪(-p) • n,y⟫_ℝ * I)))
  rw [real_inner_smul_left,neg_mul,← mul_neg]
  simp only [inv_one,ofReal_one,one_mul] at ht
  apply ht.congr
  intro r
  dsimp [extract,green]
  rw [mul_comm (exp (↑(p * ‖r • n - y‖) * I)),mul_mul_mul_comm,← exp_add,inv_div]
  push_cast
  ring_nf


theorem extract_le (hn : ‖n‖ = 1) (p : ℝ) (r : ℝ) (y : Three) (hr : 2 * ‖y‖ < r) :
    ‖extract p r * green p (r • n - y)‖ ≤ 2 := by
  have hp : 0 < r := lt_of_le_of_lt (by positivity) hr
  have he := norm_sub_norm_le (r • n) y
  rw [norm_smul,Real.norm_of_nonneg hp.le,hn,mul_one] at he
  rw [norm_mul,extract,norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_green,norm_real,
    Real.norm_of_nonneg hp.le,← div_eq_mul_inv,div_le_iff₀ (by linarith)]
  linarith

def coefficient (u : Field) (k' : Three) := ∫ y, plane (-k') y * u y

theorem far_field {u : Field} (hu : HasCompactSupport (⇑u)) (hn : ‖n‖ = 1) (p : ℝ) :
    Tendsto (fun r : ℝ => extract p r * outgoing p u (r • n)) atTop
      (𝓝 (coefficient u (p • n))) := by
  obtain ⟨R,_,h⟩ := radius hu
  simp only [outgoing,coefficient,← integral_const_mul,← mul_assoc,← neg_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 2 * ‖u y‖)
    ?_ ?_ ((u.continuous.integrable_of_hasCompactSupport hu).norm.const_mul 2) ?_
  · filter_upwards with r
    unfold green
    fun_prop
  · filter_upwards [eventually_gt_atTop (2*R)] with r hr
    filter_upwards with y
    by_cases hy : u y = 0
    · simp [hy]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (extract_le hn p r y (by linarith [h y hy]))
      (norm_nonneg _)
  · filter_upwards with y
    exact (pointwise hn p y).mul_const (u y)

/-- The coefficient of exp(i|k|r)/r after subtracting the incident plane wave. -/
def Amplitude (k n : Three) (ψ : Three → ℂ) (f : ℂ) :=
  Tendsto (fun r : ℝ => extract ‖k‖ r * (ψ (r • n) - plane k (r • n))) atTop (𝓝 f)

theorem amplitude {u : Field} (hu : HasCompactSupport (⇑u)) (hn : ‖n‖ = 1)
    (a : ℂ) (k : Three) :
    Amplitude k n (wave a k u) (-a * coefficient u (‖k‖ • n)) := by
  apply ((far_field hu hn ‖k‖).const_mul (-a)).congr
  intro r
  unfold wave
  ring



end
end Theory.SchrodingerMath.Born
