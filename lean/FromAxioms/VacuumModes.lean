import FromAxioms.Unruh

/-!
# Massless positive-frequency modes and the accelerated strip (given-horizon-thermometry)

Units c = 1. Choose the free massless scalar shell in 3+1 dimensions.
Use p = (ω + k₁)/2 and q = (ω - k₁)/2. After the azimuth is integrated
the shell measure is dp dq / (4π²). This choice of mode normalization
is part of the model. We compute the integral, including its convergence,
the sign of the regulator, and the boundary off the light cone.
-/
namespace FromAxioms.VacuumModes
open MeasureTheory Set Filter Topology Real
noncomputable section

def quadrant : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))

/-- The transverse radius of a momentum on the chosen shell. -/
theorem on_shell {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)^2 = (p-q)^2 + (2 * √(p*q))^2 := by
  rw [mul_pow, sq_sqrt (mul_nonneg hp hq)]
  ring

def wave (z : ℂ) (r : ℝ) (v : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I * (z - r) * v.1) *
    Complex.exp (-Complex.I * (z + r) * v.2)

theorem frequency (z : ℂ) (r p q : ℝ) :
    wave z r (p,q) = Complex.exp (-Complex.I * (z * (p+q) - r * (p-q) : ℂ)) := by
  rw [wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def modes (z : ℂ) (r : ℝ) : ℂ :=
  (∫ v, wave z r v ∂quadrant) / (4 * (π : ℂ)^2)

theorem two_point {z : ℂ} (hz : z.im < 0) (r : ℝ) :
    Integrable (wave z r) quadrant ∧
    modes z r = 1 / (4 * (π : ℂ)^2 * ((r : ℂ)^2 - z^2)) := by
  have hm : (-Complex.I * (z - r)).re < 0 := by simpa using hz
  have hp : (-Complex.I * (z + r)).re < 0 := by simpa using hz
  refine ⟨(integrableOn_exp_mul_complex_Ioi hm 0).mul_prod
    (integrableOn_exp_mul_complex_Ioi hp 0), ?_⟩
  unfold modes wave quadrant
  rw [integral_prod_mul (fun p : ℝ => Complex.exp (-Complex.I * (z - r) * p))
      (fun q : ℝ => Complex.exp (-Complex.I * (z + r) * q)),
    integral_exp_mul_complex_Ioi hm, integral_exp_mul_complex_Ioi hp]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_mul_div_comm,
    neg_mul_neg, one_mul]
  have he : (-Complex.I * (z - r)) * (-Complex.I * (z + r)) =
      (r : ℂ)^2 - z^2 := by
    linear_combination (z^2 - (r : ℂ)^2) * Complex.I_sq
  rw [he, div_div, mul_comm ((r : ℂ)^2 - z^2)]

/-- Approach from negative imaginary time, away from singular separations. -/
theorem boundary (t r : ℝ) (h : r^2 - t^2 ≠ 0) :
    Tendsto (fun ε : ℝ => modes (t - (ε : ℂ) * Complex.I) r)
      (𝓝[>] 0) (𝓝 ((1 / (4 * π^2 * (r^2 - t^2)) : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun ε => 1 / (4 * (π : ℂ)^2 * ((r : ℂ)^2 -
    ((t : ℂ) - (ε : ℂ) * Complex.I)^2))
  have hn : (r : ℂ)^2 - (t : ℂ)^2 ≠ 0 := by exact_mod_cast h
  have hc : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by exact_mod_cast (show 4 * π^2 ≠ 0 by positivity)) hn
  have he : F 0 = ((1 / (4 * π^2 * (r^2 - t^2)) : ℝ) : ℂ) := by simp [F]
  rw [← he]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (two_point (z := (t : ℂ) - ε * Complex.I) (by
    simpa using (show 0 < ε from he)) r).2.symm

/-- In the frame centered on two proper times the spatial separation
vanishes. The complex time separation remains in the lower half plane. -/
def delay (a : ℝ) (z : ℂ) := 2 * Complex.sinh (a * z / 2) / a
def period (a : ℝ) := 2 * π / a
def strip (a : ℝ) := {z : ℂ | -period a < z.im ∧ z.im < 0}
def accelerated (a : ℝ) (z : ℂ) := modes (delay a z) 0

theorem lower {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ strip a) :
    (delay a z).im < 0 := by
  let w := (a : ℂ) * z / 2
  have hi : w.im = a * z.im / 2 := by simp [w]
  have hu : w.im < 0 := by
    rw [hi]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hz.2) (by norm_num)
  have hl : -π < w.im := by
    have hx : -(2 * π) / a < z.im := by rw [neg_div]; exact hz.1
    rw [hi]
    linarith [(div_lt_iff₀ ha).mp hx]
  have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hu hl
  have hs : (Complex.sinh w).im < 0 := by
    rw [← Complex.re_add_im w, Unruh.sinh_add_mul_I]
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add] using! mul_neg_of_pos_of_neg (Real.cosh_pos w.re) hsin
  change (2 * Complex.sinh w / (a : ℂ)).im < 0
  rw [Complex.div_ofReal_im]
  apply div_neg_of_neg_of_pos _ ha
  simpa using! mul_neg_of_pos_of_neg (show (0:ℝ) < 2 by norm_num) hs

theorem nonzero {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ strip a) :
    Complex.sinh (a * z / 2) ≠ 0 := by
  have h := lower ha hz
  intro he
  simp [delay, he] at h

theorem accelerated_eq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ strip a) :
    accelerated a z = Unruh.vacuumOnWorldline 1 a z := by
  have hn := nonzero ha hz
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [accelerated, (two_point (lower ha hz) _).2, Unruh.vacuumOnWorldline_natural_units,
    delay, Complex.ofReal_zero]
  field_simp
  ring

theorem analytic {a : ℝ} (ha : 0 < a) : AnalyticOnNhd ℂ (accelerated a) (strip a) := by
  have ho : IsOpen (strip a) := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  apply DifferentiableOn.analyticOnNhd _ ho
  apply DifferentiableOn.congr (f := Unruh.vacuumOnWorldline 1 a) _ (fun _ hz => accelerated_eq ha hz)
  intro z hz
  unfold Unruh.vacuumOnWorldline
  simp only [Complex.ofReal_one, mul_one]
  apply DifferentiableAt.differentiableWithinAt
  exact (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 (nonzero ha hz))

/-- Swapping the proper times reverses their real difference and keeps
the positive regulator. The two sides agree for every regulator inside
the strip, before taking any boundary value. -/
theorem reverse_order {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (hb : ε < period a) (s : ℝ) :
    accelerated a ((s : ℂ) - ((period a - ε : ℝ) : ℂ) * Complex.I) =
      accelerated a ((-s : ℝ) - (ε : ℂ) * Complex.I) := by
  rw [accelerated_eq ha (by simp [strip]; constructor <;> linarith),
      accelerated_eq ha (by simp [strip]; constructor <;> linarith)]
  have h := Unruh.vacuumOnWorldline_kms 1 a one_ne_zero ha.ne' (s + (ε : ℂ)*Complex.I)
  simp only [mul_one] at h
  unfold period
  push_cast at h ⊢
  convert h using 2 <;> ring

end
end FromAxioms.VacuumModes
