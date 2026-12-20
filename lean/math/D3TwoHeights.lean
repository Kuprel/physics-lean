import math.D3FixedHeight

/-!
# Reading a charge density from two interior heights

The ratio of the two magnitudes cancels any common nonzero
calibration. A positive root followed by a rational expression
recovers the limiting density below the maximal charge.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

def ratioAt (q : ℕ) (a Y Z : ℝ) :=
  (fraction (1-a) Y / fraction (1-a) Z) ^ (q+2)

def infer (q : ℕ) (Y Z ratio : ℝ) :=
  let t := ratio ^ (((q+2:ℕ):ℝ)⁻¹)
  1 - (1-t)*Y^2*Z^2 / (t*Z^2-Y^2)

def contrast (N k q : ℕ) (Y Z : ℝ) :=
  ‖interior N k q Y‖ / ‖interior N k q Z‖

variable {K : ℕ → ℕ} {a b Y Z : ℝ} {q : ℕ}

theorem same_calibration {c : ℂ} (hc : c ≠ 0) (N k q : ℕ) (Y Z : ℝ) :
    ‖c * interior N k q Y‖ / ‖c * interior N k q Z‖ = contrast N k q Y Z := by
  rw [norm_mul,norm_mul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc),contrast]

theorem fraction_pos (ha : a ≤ 1) (hy : 0 < Y) : 0 < fraction (1-a) Y := by
  have t := sub_nonneg.mpr ha
  unfold fraction
  positivity

theorem coefficient_ne (u : 2 ≤ q) (ha : a < 1) : coefficientAt q a ≠ 0 := by
  have t := sub_pos.mpr ha
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    (Complex.ofReal_ne_zero.mpr (by positivity))

theorem profile_norm (q : ℕ) (ha : a ≤ 1) (hy : 0 < Y) :
    ‖heightProfile q a Y‖ = fraction (1-a) Y ^ (q+2) * ‖coefficientAt q a‖ := by
  rw [heightProfile,norm_mul,Complex.norm_real,Real.norm_eq_abs,attenuation,
    abs_of_nonneg (pow_nonneg (fraction_pos ha hy).le _)]

theorem contrast_limit (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a < 1)
    (u : 2 ≤ q) (hy : 0 < Y) (hz : 0 < Z) :
    Tendsto (fun N => contrast N (K N) q Y Z) atTop (𝓝 (ratioAt q a Y Z)) := by
  have d := norm_ne_zero_iff.mpr (coefficient_ne u ha)
  have p : ‖heightProfile q a Z‖ ≠ 0 := by
    rw [profile_norm q ha.le hz]
    exact mul_ne_zero (pow_ne_zero _ (fraction_pos ha.le hz).ne') d
  have t := (fixed_height h g e ha.le u hy).norm.div (fixed_height h g e ha.le u hz).norm p
  rw [profile_norm _ ha.le hy,profile_norm _ ha.le hz,mul_div_mul_right _ _ d,← div_pow] at t
  exact t

theorem root_ratio (q : ℕ) (ha : a ≤ 1) (hy : 0 < Y) (hz : 0 < Z) :
    (ratioAt q a Y Z) ^ (((q+2:ℕ):ℝ)⁻¹) = fraction (1-a) Y / fraction (1-a) Z :=
  Real.pow_rpow_inv_natCast (div_pos (fraction_pos ha hy) (fraction_pos ha hz)).le (by omega)

theorem ratio_gap (ha : a ≤ 1) (hy : 0 < Y) (d : Y < Z) :
    0 < fraction (1-a) Y / fraction (1-a) Z * Z^2 - Y^2 := by
  have hz := hy.trans d
  have u := sub_nonneg.mpr ha
  unfold fraction
  field_simp
  rw [zero_mul]
  apply mul_pos (by positivity)
  linarith [sq_lt_sq' (by linarith : -Z < Y) d]

theorem recover_density (q : ℕ) (ha : a ≤ 1) (hy : 0 < Y) (d : Y < Z) :
    infer q Y Z (ratioAt q a Y Z) = a := by
  have hz := hy.trans d
  have u := sub_nonneg.mpr ha
  have p := (ratio_gap ha hy d).ne'
  unfold infer
  rw [root_ratio q ha hy hz]
  dsimp only
  apply sub_eq_iff_eq_add.mpr
  symm
  rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff p]
  unfold fraction
  field_simp
  ring

theorem distinguish_ratio (q : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hy : 0 < Y) (d : Y < Z) :
    ratioAt q a Y Z = ratioAt q b Y Z ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  exact (recover_density q ha hy d).symm.trans ((congrArg (infer q Y Z) e).trans (recover_density q hb hy d))

theorem inferred_limit (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a < 1)
    (u : 2 ≤ q) (hy : 0 < Y) (d : Y < Z) :
    Tendsto (fun N => infer q Y Z (contrast N (K N) q Y Z)) atTop (𝓝 a) := by
  have hz := hy.trans d
  have t := contrast_limit h g e ha u hy hz
  have j : ratioAt q a Y Z ≠ 0 := pow_ne_zero _
    (div_pos (fraction_pos ha.le hy) (fraction_pos ha.le hz)).ne'
  have p : ratioAt q a Y Z ^ (((q+2:ℕ):ℝ)⁻¹) * Z^2 - Y^2 ≠ 0 := by
    rw [root_ratio q ha.le hy hz]
    exact (ratio_gap ha.le hy d).ne'
  have v : ContinuousAt (infer q Y Z) (ratioAt q a Y Z) := by
    unfold infer
    fun_prop (disch := first | exact p | exact j | positivity)
  have s := v.tendsto.comp t
  rw [recover_density _ ha.le hy d] at s
  exact s

end
end Theory.Giant.Sea
