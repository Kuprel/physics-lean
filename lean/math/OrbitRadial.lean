import Mathlib
import math.Irreducible

/-!
# Schwarzschild geodesics and circular orbits

Use ingoing coordinates (v,r,φ) in the orbital plane. The affine
velocities are w, u, ω. The norm is −ε, where ε is zero for light and
one for a unit mass. None of the first integrals divides by the lapse.
-/

namespace Theory.Orbit
noncomputable section
open Real Filter MeasureTheory Set Topology

def lapse (M r : ℝ) := 1 - 2*M/r
def energy (M r w u : ℝ) := lapse M r * w - u
def angular (r ω : ℝ) := r^2 * ω
def potential (M ε L r : ℝ) := lapse M r * (ε + L^2/r^2)
def slope (M ε L r : ℝ) := 2*(M*ε*r^2 - L^2*(r-3*M))/r^4
def second (M ε L r : ℝ) := -4*M*ε/r^3 + 6*L^2/r^4 - 24*M*L^2/r^5

variable {M ε r L : ℝ}

theorem derivatives (hr : 0 < r) (M ε L : ℝ) :
    HasDerivAt (potential M ε L) (slope M ε L r) r ∧
    HasDerivAt (slope M ε L) (second M ε L r) r := by
  have h := hasDerivAt_id' r
  constructor
  · unfold potential lapse slope
    convert ((((hasDerivAt_const r (2*M)).div h hr.ne').const_sub 1).mul
      (((hasDerivAt_const r (L^2)).div (h.pow 2) (by simp [hr.ne'])).const_add ε)) using 1
    all_goals first | rfl | (dsimp; field_simp; ring)
  · unfold slope second
    convert (((((h.pow 2).const_mul (M*ε)).sub ((h.sub_const _).const_mul (L^2))).const_mul 2).div
      (h.pow 4) (by simp [hr.ne'])) using 1
    all_goals first | rfl | (dsimp; field_simp; ring)

/-- The equatorial affine geodesic equations in the regular chart. -/
structure Geodesic (M ε : ℝ) (r w u ω : ℝ → ℝ) (t : ℝ) : Prop where
  radius : 0 < r t
  dr : HasDerivAt r (u t) t
  dv : HasDerivAt w (-M/(r t)^2 * (w t)^2 + r t * (ω t)^2) t
  du : HasDerivAt u (-M/(r t)^2 * (lapse M (r t)*(w t)^2 - 2*w t*u t) +
    lapse M (r t)*r t*(ω t)^2) t
  dφ : HasDerivAt ω (-2*u t*ω t/r t) t
  norm : lapse M (r t)*(w t)^2 - 2*w t*u t - (r t)^2*(ω t)^2 = ε

theorem radial_integral {r w u ω : ℝ → ℝ} {t : ℝ} (h : Geodesic M ε r w u ω t) :
    HasDerivAt (fun s => energy M (r s) (w s) (u s)) 0 t ∧
    HasDerivAt (fun s => angular (r s) (ω s)) 0 t ∧
    (u t)^2 + potential M ε (angular (r t) (ω t)) (r t) = (energy M (r t) (w t) (u t))^2 ∧
    HasDerivAt u (-(slope M ε (angular (r t) (ω t)) (r t))/2) t := by
  have hp := h.radius
  refine ⟨?_,?_,?_,?_⟩
  · apply (((((hasDerivAt_const t (2*M)).div h.dr hp.ne').const_sub 1).mul h.dv).sub h.du).congr_deriv
    simp only [lapse, Pi.div_apply]; field_simp; ring
  · apply ((h.dr.pow 2).mul h.dφ).congr_deriv
    simp only [Pi.pow_apply]
    field_simp; ring
  · rw [← h.norm]
    unfold energy angular potential lapse
    field_simp; ring
  · apply h.du.congr_deriv
    rw [← h.norm]
    unfold slope angular lapse
    field_simp; ring

theorem photon_sphere (hr : 0 < r) (hl : L ≠ 0) :
    slope M 0 L r = 0 ↔ r = 3*M := by
  simp [slope, hr.ne',hl,sub_eq_zero]

theorem massive_circle (hm : 0 < M) (hr : 0 < r) (h : slope M 1 L r = 0) :
    3*M < r ∧ L^2 = M*r^2/(r-3*M) ∧
      second M 1 L r = 2*M*(r-6*M)/(r^3*(r-3*M)) := by
  have e : M*r^2 = L^2*(r-3*M) := by
    simpa [slope,hr.ne',sub_eq_zero] using h
  have hp : 0 < r-3*M := by
    by_contra! hh
    have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) hh
    rw [← e] at he
    exact (by positivity : 0 < M*r^2).not_ge he
  have he := (eq_div_iff hp.ne').mpr e.symm
  refine ⟨sub_pos.mp hp,he,?_⟩
  rw [second, eq_div_iff (mul_pos (pow_pos hr 3) hp).ne']
  field_simp
  linear_combination -(6*r - 24*M) * e

theorem stability (hm : 0 < M) (hr : 0 < r) (h : slope M 1 L r = 0) :
    (0 ≤ second M 1 L r ↔ 6*M ≤ r) ∧ (second M 1 L r = 0 ↔ r = 6*M) := by
  obtain ⟨hp,_,he⟩ := massive_circle hm hr h
  have hd := mul_pos (pow_pos hr 3) (sub_pos.mpr hp)
  rw [he, le_div_iff₀ hd, zero_mul, ← mul_zero (2*M), mul_le_mul_iff_right₀ (by positivity)]
  simp [div_eq_zero_iff, hd.ne',hm.ne', sub_nonneg,sub_eq_zero]

theorem isco (hm : 0 < M) :
    slope M 1 (√12*M) (6*M) = 0 ∧ second M 1 (√12*M) (6*M) = 0 := by
  simp only [slope,second,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
  constructor <;> field_simp <;> ring

end
end Theory.Orbit

/-!
# Differentiating the regularized orbital integrals at zero mass

Anomaly and closest-approach substitutions remove the turning-point
singularities before differentiation. Compact parameter rectangles
give uniform domination of the first derivative.
-/

namespace Theory.Orbit
noncomputable section
open Real Filter MeasureTheory Set Topology

abbrev Kernel := ℝ → ℝ → ℝ
def small := Icc (-(1/16) : ℝ) (1/16)

structure Regular (b : ℝ) (F G : Kernel) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (small ×ˢ uIcc 0 b)
  rate : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (small ×ˢ uIcc 0 b)
  diff : ∀ x ∈ uIcc 0 b, ∀ t ∈ small, HasDerivAt (fun s => F s x) (G t x) t

variable {b : ℝ} {F G H J : Kernel}

theorem Regular.integral (h : Regular b F G) :
    HasDerivAt (fun t => ∫ x in (0:ℝ)..b, F t x) (∫ x in (0:ℝ)..b, G 0 x) 0 := by
  have hs : small ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have ct (t) (ht : t ∈ small) : ContinuousOn (F t) (uIcc 0 b) :=
    h.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  have cg : ContinuousOn (G 0) (uIcc 0 b) :=
    h.rate.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨mem_of_mem_nhds hs,hx⟩)
  obtain ⟨c,hc⟩ := (IsCompact.prod (show IsCompact small from isCompact_Icc)
    isCompact_uIcc).exists_bound_of_continuousOn h.rate
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => c) hs ?_ (ct 0 (mem_of_mem_nhds hs)).intervalIntegrable
    ((cg.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hs] with t ht
    exact ((ct t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun x hx t ht => hc (t,x) ⟨ht,uIoc_subset_uIcc hx⟩
  · exact Eventually.of_forall fun x hx => h.diff x (uIoc_subset_uIcc hx)

theorem Regular.product (f : Regular b F G) (h : Regular b H J) :
    Regular b (fun t x => F t x * H t x)
      (fun t x => G t x * H t x + F t x * J t x) :=
  ⟨f.cont.mul h.cont, (f.rate.mul h.cont).add (f.cont.mul h.rate),
    fun x hx t ht => (f.diff x hx t ht).mul (h.diff x hx t ht)⟩

def kernel (a : ℝ → ℝ) (t x : ℝ) := 1 / √(1 - 2*t*a x)
def rate (a : ℝ → ℝ) (t x : ℝ) := a x / (√(1 - 2*t*a x))^3

theorem regular (a : ℝ → ℝ) (ha : ContinuousOn a (uIcc 0 b))
    (hb : ∀ x ∈ uIcc 0 b, 0 ≤ a x ∧ a x ≤ 4) :
    Regular b (kernel a) (rate a) := by
  have hp (t) (ht : t ∈ small) (x) (hx : x ∈ uIcc 0 b) : 0 < 1 - 2*t*a x := by
    nlinarith only [ht.2,(hb x hx).1,(hb x hx).2]
  have hc : ContinuousOn (fun p : ℝ × ℝ => a p.2) (small ×ˢ uIcc 0 b) :=
    ha.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have hr : ContinuousOn (fun p : ℝ × ℝ => √(1 - 2*p.1*a p.2)) (small ×ˢ uIcc 0 b) :=
    (continuousOn_const.sub ((continuousOn_const.mul continuous_fst.continuousOn).mul hc)).sqrt
  have hn (p : ℝ × ℝ) (h : p ∈ small ×ˢ uIcc 0 b) :
      √(1 - 2*p.1*a p.2) ≠ 0 := (Real.sqrt_pos.2 (hp _ h.1 _ h.2)).ne'
  refine ⟨continuousOn_const.div hr hn, hc.div (hr.pow 3) (fun p h => pow_ne_zero _ (hn p h)), ?_⟩
  intro x hx t ht
  have hs := hp t ht x hx
  have he := ((((hasDerivAt_id' t).const_mul 2).mul_const (a x)).const_sub 1).sqrt hs.ne'
  apply ((hasDerivAt_const t (1:ℝ)).div he (Real.sqrt_pos.2 hs).ne').congr_deriv
  unfold rate
  field_simp
  ring

@[simp] theorem kernel_zero (a : ℝ → ℝ) (x : ℝ) : kernel a 0 x = 1 := by simp [kernel]
@[simp] theorem rate_zero (a : ℝ → ℝ) (x : ℝ) : rate a 0 x = a x := by simp [rate]

end
end Theory.Orbit

/-!
# Weak-field precession and bending

We take the derivative of the exact angular quadrature. The mass is
measured in units of the semilatus rectum or of the distance of closest
approach. Both substitutions below cancel the zeros at the apsides.
-/

namespace Theory.Orbit
noncomputable section
open Real Filter MeasureTheory Set Topology

def cubic (μ C ℓ x : ℝ) := C - (1 - 2*μ*x)*(ℓ+x^2)

/-- x = p/r, dφ/dτ = L/r². -/
theorem normalized {M r p u E L ε : ℝ} (hr : 0 < r) (hp : 0 < p) (hL : L ≠ 0)
    (he : u^2 + potential M ε L r = E^2) :
    (-p*u/L)^2 = cubic (M/p) (p^2*E^2/L^2) (p^2*ε/L^2) (p/r) := by
  rw [← he]
  unfold cubic potential lapse
  field_simp
  ring

/-- Subtraction of the linear interpolant through both apsides. -/
theorem anomaly {μ C ℓ e : ℝ} (h₁ : cubic μ C ℓ (1+e) = 0)
    (h₂ : cubic μ C ℓ (1-e) = 0) (χ : ℝ) :
    cubic μ C ℓ (1+e*cos χ) = (e*sin χ)^2 * (1-2*μ*(3+e*cos χ)) := by
  rw [mul_pow,sin_sq]
  unfold cubic at *
  linear_combination (1+cos χ)/2 * h₁ + (1-cos χ)/2 * h₂

def advance (e μ : ℝ) := (∫ χ in (0:ℝ)..2*π, kernel (fun x => 3+e*cos x) μ χ) - 2*π

theorem advance_rate {e : ℝ} (he : e ∈ Icc (0:ℝ) 1) :
    advance e 0 = 0 ∧ HasDerivAt (advance e) (6*π) 0 := by
  let a := fun x : ℝ => 3+e*cos x
  have hc : Continuous a := by unfold a; fun_prop
  have h : Regular (2*π) (kernel a) (rate a) := by
    apply regular a hc.continuousOn
    intro x _
    unfold a
    constructor <;> nlinarith [he.1,he.2,neg_one_le_cos x,cos_le_one x]
  have hi : (∫ x in (0:ℝ)..2*π, a x) = 6*π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 3*x + e*sin x) _ (hc.intervalIntegrable _ _)]
    · simp [sin_two_pi]; ring
    · intro x _
      simpa [a] using! ((hasDerivAt_id' x).const_mul 3).add ((hasDerivAt_sin x).const_mul e)
  exact ⟨by simp [advance],by simpa only [rate_zero,hi] using! h.integral.sub_const (2*π)⟩

/-- For turning radii a(1±e) the semilatus rectum is a(1-e²). -/
theorem perihelion {e : ℝ} (he : e ∈ Icc (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (fun M => advance e (M/(a*(1-e^2)))) (6*π/(a*(1-e^2))) 0 := by
  have h := (advance_rate he).2
  have g := (hasDerivAt_id' (0:ℝ)).div_const (a*(1-e^2))
  rw [← zero_div (a*(1-e^2))] at h
  simpa only [Function.comp_def, mul_one_div] using h.comp 0 g

def light (x : ℝ) := x + 1/(1+x)

/-- At r = r₀, x = 1 and C = 1 − 2ν. Here ν = M/r₀. -/
theorem null_factor {x : ℝ} (hx : 0 ≤ x) (ν : ℝ) :
    cubic ν (1-2*ν) 0 x = (1-x^2)*(1-2*ν*light x) := by
  unfold cubic light
  field_simp
  ring

theorem light_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ light x ∧ light x ≤ 4 := by
  have hs := hx.1
  unfold light
  refine ⟨by positivity,?_⟩
  have ht : 1/(1+x) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith [hx.2]

def bend (ν : ℝ) := 2*(∫ θ in (0:ℝ)..π/2, kernel (fun x => light (sin x)) ν θ) - π

theorem bend_rate : bend 0 = 0 ∧ HasDerivAt bend 4 0 := by
  let a := fun x : ℝ => light (sin x)
  have hs (x) (hx : x ∈ uIcc (0:ℝ) (π/2)) : sin x ∈ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le (by positivity)] at hx
    exact ⟨sin_nonneg_of_mem_Icc ⟨hx.1,by linarith [hx.2,pi_pos]⟩,sin_le_one x⟩
  have hn (x) (hx : x ∈ uIcc (0:ℝ) (π/2)) : 1+sin x ≠ 0 := by
    linarith [(hs x hx).1]
  have hc : ContinuousOn a (uIcc 0 (π/2)) :=
    continuous_sin.continuousOn.add
      (continuousOn_const.div (continuousOn_const.add continuous_sin.continuousOn) hn)
  have h := regular a hc (fun x hx => light_bounds (hs x hx))
  have hi : (∫ x in (0:ℝ)..π/2, a x) = 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -cos x - cos x/(1+sin x)) _ hc.intervalIntegrable]
    · norm_num
    · intro x hx
      apply ((hasDerivAt_cos x).neg.sub ((hasDerivAt_cos x).div
        ((hasDerivAt_sin x).const_add 1) (hn x hx))).congr_deriv
      unfold a light
      have hp := hn x hx
      field_simp
      linear_combination sin_sq_add_cos_sq x
  refine ⟨by simp [bend];ring,?_⟩
  apply ((h.integral.const_mul 2).sub_const π).congr_deriv
  rw [show rate a 0 = a from funext (rate_zero a),hi]
  norm_num

def impact (ν : ℝ) := ν*√(1-2*ν)

theorem impact_rate : HasDerivAt impact 1 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  apply (h.mul (((h.const_mul 2).const_sub 1).sqrt (by norm_num))).congr_deriv
  norm_num

/-- The turning equation fixes b = L/E and hence ν√(1−2ν) = M/b. -/
theorem impact_parameter {M p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (ht : (p/b)^2 = 1-2*(M/p)) : impact (M/p) = M/b := by
  rw [impact,← ht,sqrt_sq (by positivity)]
  field_simp

theorem deflection : bend 0 = 0 ∧ HasDerivAt (fun ν => bend ν - 4*impact ν) 0 0 :=
  ⟨bend_rate.1,by simpa using! bend_rate.2.sub (impact_rate.const_mul 4)⟩


end
end Theory.Orbit

/-!
# One-way Schwarzschild time delay

Write r = r₀ cosh y, with closest approach r₀. The mass parameter
ν = M/r₀ and the time t/r₀ are dimensionless. Subtract the flat
travel time to the same radius with the same closest approach. The
logarithmic term is isolated with an endpoint-independent error bound
on the coefficient of M.
-/

namespace Theory.Orbit
noncomputable section
open Real Filter MeasureTheory Set Topology

def ratio (y : ℝ) := 1/cosh y
def optical (y : ℝ) := light (ratio y)

theorem ratios (y : ℝ) : ratio y ∈ Icc (0:ℝ) 1 := by
  have hp := cosh_pos y
  exact ⟨by unfold ratio; positivity, (div_le_iff₀ hp).mpr (by simp)⟩

/-- Schwarzschild time satisfies f dt/dτ = E. Cancel the radial
turning factor against (dr/dy)² in the squared time quadrature. -/
theorem time_factor (ν y : ℝ) :
    sinh y ^ 2 * (1-2*ν*optical y) =
      cosh y ^ 2 * cubic ν (1-2*ν) 0 (ratio y) := by
  rw [null_factor (ratios y).1,← mul_assoc]
  congr 1
  unfold ratio
  have hp := cosh_pos y
  rw [div_pow, mul_sub,mul_one,one_pow,mul_one_div,div_self (by positivity)]
  linarith [cosh_sq_sub_sinh_sq y]

def travel (ν y : ℝ) :=
  kernel ratio ν y * kernel ratio ν y * kernel optical ν y * cosh y

def delay (Y ν : ℝ) :=
  √(1-2*ν) * (∫ y in (0:ℝ)..Y, travel ν y) - sinh Y

def coefficient (Y : ℝ) := 2*Y + sinh Y/(1+cosh Y)

theorem time_integral (Y : ℝ) :
    HasDerivAt (fun t => ∫ y in (0:ℝ)..Y, travel t y) (sinh Y + coefficient Y) 0 := by
  have hc : Continuous ratio :=
    continuous_const.div continuous_cosh (fun x => (cosh_pos x).ne')
  have hd : Continuous fun x => 1 + ratio x := continuous_const.add hc
  have hn : ∀ x, 1 + ratio x ≠ 0 := fun x => by linarith [(ratios x).1]
  have ho : Continuous optical := hc.add (continuous_const.div hd hn)
  have r : Regular Y (kernel ratio) (rate ratio) :=
    regular ratio hc.continuousOn (fun x _ => ⟨(ratios x).1,by linarith [(ratios x).2]⟩)
  have s : Regular Y (kernel optical) (rate optical) :=
    regular optical ho.continuousOn (fun x _ => light_bounds (ratios x))
  have c : Regular Y (fun _ x => cosh x) (fun _ _ => 0) :=
    ⟨(continuous_cosh.comp continuous_snd).continuousOn,continuousOn_const,
      fun x _ t _ => hasDerivAt_const t (cosh x)⟩
  apply ((((r.product r).product s).product c).integral).congr_deriv
  simp only [rate_zero,kernel_zero,one_mul,mul_one,mul_zero,add_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => sinh y + coefficient y)]
  · simp [coefficient]
  · intro y _
    have hp := cosh_pos y
    apply ((hasDerivAt_sinh y).add (((hasDerivAt_id' y).const_mul 2).add
      ((hasDerivAt_sinh y).div ((hasDerivAt_cosh y).const_add 1) (by positivity)))).congr_deriv
    unfold optical light ratio
    field_simp
    linear_combination (1+cosh y) * cosh_sq_sub_sinh_sq y
  · exact (((hc.add hc).add ho).mul continuous_cosh).intervalIntegrable _ _

theorem delay_rate (Y : ℝ) :
    delay Y 0 = 0 ∧ HasDerivAt (delay Y) (coefficient Y) 0 := by
  have hi : (∫ y in (0:ℝ)..Y, travel 0 y) = sinh Y := by
    simp only [travel,kernel_zero,one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := sinh)
      (fun y _ => hasDerivAt_sinh y) (continuous_cosh.intervalIntegrable _ _)]
    simp
  refine ⟨by simp [delay,hi],?_⟩
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_sub 1).sqrt (by norm_num)
  apply ((h.mul (time_integral Y)).sub_const (sinh Y)).congr_deriv
  rw [hi]
  norm_num

theorem difference {Y : ℝ} (hy : 0 ≤ Y) :
    |coefficient Y - 2*log (2*cosh Y)| ≤ 2*log 2 + 1 := by
  have hp := cosh_pos Y
  have hs := sinh_nonneg_iff.mpr hy
  have h₁ : 0 ≤ sinh Y / (1+cosh Y) := by positivity
  have h₂ : sinh Y / (1+cosh Y) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [sinh_lt_cosh Y]
  have h₃ : Y ≤ log (2*cosh Y) := by
    exact (log_exp Y).symm.le.trans (log_le_log (exp_pos Y) (by rw [← cosh_add_sinh]; linarith [sinh_lt_cosh Y]))
  have h₄ : log (2*cosh Y) ≤ log 2 + Y := by
    rw [log_mul (by norm_num) hp.ne']
    exact add_le_add le_rfl ((log_le_log hp (by rw [← cosh_add_sinh Y]; linarith : cosh Y ≤ exp Y)).trans_eq (log_exp Y))
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold coefficient
  exact abs_le.mpr ⟨by linarith,by linarith⟩


/-- Add the incoming and outgoing legs. In the linear term, b is
the zero-mass impact parameter r₀. The remainder below is uniformly
bounded as both rᵢ/b tend to infinity. -/
theorem shapiro {b r₁ r₂ Y₁ Y₂ : ℝ} (hb : 0 < b) (h₁ : 0 ≤ Y₁) (h₂ : 0 ≤ Y₂)
    (hr₁ : r₁ = b*cosh Y₁) (hr₂ : r₂ = b*cosh Y₂) :
    ∃ R : ℝ, |R| ≤ 4*log 2 + 2 ∧
      HasDerivAt (fun M => b*(delay Y₁ (M/b) + delay Y₂ (M/b)))
        (2*log (4*r₁*r₂/b^2) + R) 0 := by
  refine ⟨coefficient Y₁ + coefficient Y₂ - 2*log (4*r₁*r₂/b^2),?_,?_⟩
  · rw [hr₁,hr₂,show 4*(b*cosh Y₁)*(b*cosh Y₂)/b^2 = (2*cosh Y₁)*(2*cosh Y₂)
      by field_simp; ring,log_mul (by positivity) (by positivity)]
    obtain ⟨a,c⟩ := abs_le.mp (difference h₁)
    obtain ⟨d,e⟩ := abs_le.mp (difference h₂)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have h := (delay_rate Y₁).2.add (delay_rate Y₂).2
    rw [← zero_div b] at h
    apply ((h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const b)).const_mul b).congr_deriv
    field_simp
    ring


/-! ## Matching the regular quadratures to the radial first integral -/

theorem kernel_sq {a : ℝ → ℝ} {μ x : ℝ} (h : 0 < 1-2*μ*a x) :
    (kernel a μ x)^2 * (1-2*μ*a x) = 1 := by
  rw [kernel,div_pow,sq_sqrt h.le,one_pow,div_mul_cancel₀ _ h.ne']

theorem anomaly_quadrature {μ C ℓ e χ : ℝ} (h₁ : cubic μ C ℓ (1+e) = 0)
    (h₂ : cubic μ C ℓ (1-e) = 0) (hp : 0 < 1-2*μ*(3+e*cos χ)) :
    (kernel (fun x => 3+e*cos x) μ χ)^2 * cubic μ C ℓ (1+e*cos χ) = (e*sin χ)^2 := by
  rw [anomaly h₁ h₂,mul_left_comm,kernel_sq (a := fun x => 3+e*cos x) hp,mul_one]

theorem light_quadrature {ν θ : ℝ} (hs : 0 ≤ sin θ) (hp : 0 < 1-2*ν*light (sin θ)) :
    (kernel (fun x => light (sin x)) ν θ)^2 * cubic ν (1-2*ν) 0 (sin θ) = cos θ ^ 2 := by
  rw [null_factor hs,mul_left_comm,kernel_sq (a := fun x => light (sin x)) hp,mul_one,sin_sq]
  ring

theorem time_quadrature {ν y : ℝ} (hn : 0 ≤ 1-2*ν)
    (hf : 0 < 1-2*ν*ratio y) (ho : 0 < 1-2*ν*optical y) :
    (√(1-2*ν) * travel ν y * (1-2*ν*ratio y))^2 * cubic ν (1-2*ν) 0 (ratio y) =
      (1-2*ν) * sinh y ^ 2 := by
  unfold travel
  simp only [mul_pow,sq_sqrt hn]
  calc
    _ = (1-2*ν) * (kernel ratio ν y ^ 2 * (1-2*ν*ratio y))^2 *
        kernel optical ν y ^ 2 * (cosh y ^ 2 * cubic ν (1-2*ν) 0 (ratio y)) := by ring
    _ = (1-2*ν) * sinh y ^ 2 := by
      rw [← time_factor,kernel_sq hf,one_pow,mul_one,mul_assoc,mul_left_comm
        (kernel optical ν y ^ 2),kernel_sq ho,mul_one]


end
end Theory.Orbit
