import Mathlib
import FromAxioms.Horizon
import FromAxioms.Scales

/-!
# Where the temperature of a horizon comes from

The page uses two formulas without proof. An observer with steady acceleration `a` finds
empty space warm, at the temperature `ħ a / (2 π c k_B)`. That is Unruh's result. A black
hole of mass `M` glows at the temperature `ħ c³ / (8 π G M k_B)`. That is Hawking's result.

Both come out of quantum field theory, which Lean's library does not have. This file checks
the mathematics that sits between a few cited facts of field theory and the two formulas.

## What is taken as given

Three facts of quantum field theory are cited and not proved here.

1. In empty space, the two-point function of a massless field at two events is
   `1 / (4 π² · interval)`, up to a constant factor that depends on the units and plays no
   part below. Here the interval is the squared distance minus the squared light-travel
   time, so it is negative when one event can signal to the other.
2. A state is thermal at the temperature `T` when its two-point function along a worldline is
   even and repeats in imaginary time with the period `ħ / (k_B T)`. This is the KMS
   condition. For a field at rest it comes from a sum over images, one for each turn of
   imaginary time.
3. The number of quanta that an observer counts in a mode is `β²`, where the Bogoliubov
   coefficients `α` and `β` of the mode obey `α² - β² = 1`. Here `α` and `β` are the sizes of
   the mode on the observer's side of the horizon and on the far side, after the mode is
   continued around the horizon in the direction that Lean's principal branch of the complex
   power takes. That direction is the one fixed by positive frequency for a freely falling
   observer. The ratio `β / α` then follows from the mode, see
   `planck_at_unruh_from_modes`.

One definition is also taken from general relativity: the surface gravity of a black hole is
`c² f'(r_s) / 2`, where `f r = 1 - r_s / r`.

## What is checked

* `interval_eq`: along the accelerated worldline the interval between clock readings `τ`
  and `τ'` is `-(4 c⁴ / a²) sinh² (a (τ - τ') / (2 c))`.
* `vacuumOnWorldline_eq_interval`: so fact 1 gives the function `vacuumOnWorldline`.
* `vacuumOnWorldline_neg`, `vacuumOnWorldline_periodic`, `vacuumOnWorldline_no_smaller_period`:
  that function is even, it repeats in imaginary time with the period `2 π c / a`, and with
  no smaller period.
* `vacuumOnWorldline_eq_thermal`: it is exactly the thermal function of a field at rest with
  that period.
* `hasSum_images`, `thermal_eq_sum_of_images`: the thermal function is the sum over images
  of the function seen by an observer at rest, and the sum converges.
* `unruh_temperature`: by fact 2 the temperature is `ħ a / (2 π c k_B)`.
* `norm_cpow_I_of_neg`, `norm_continued_mode`, `mode_weight_ratio`: a mode `x ^ (i μ)`
  continued to the other side of the horizon changes size by the factor `e ^ (-π μ)`.
* `planck_from_bogoliubov`, `planck_from_modes`, `planck_at_unruh_temperature`: with fact 3
  this gives Planck's law at the same temperature. The first and the last take the ratio
  `β² = e ^ (-2 π c ω / a) α²` as a hypothesis, which is the Boltzmann factor itself.
* `null_coordinate`, `rindler_mode_eq_cpow`, `unruh_mode_ratio`, `planck_at_unruh_from_modes`:
  the observer's mode of frequency `ω` is `x ^ (i μ)` in the light-cone coordinate `x`, with
  `μ = c ω / a`. So the ratio comes from the mode, and with fact 3 alone the observer counts
  Planck's number of quanta at Unruh's temperature. `unruh_modes_normalizable` shows the
  normalization can be met.
* `surfaceGravity_schwarzschild`, `hawking_temperature`: the surface gravity of a black hole
  is `c⁴ / (4 G M)`, and the same rule then gives Hawking's temperature.
* `properDistance_hasDerivAt`, `properDistance_continuousAt`, `near_horizon_limit`: close to
  the horizon of a black hole the geometry is the one seen by an accelerated observer.
* `euclidean_speed`, `euclidean_periodic`, `euclidean_no_smaller_period`: in imaginary time
  that geometry is a flat plane in polar coordinates, and the polar angle first comes back
  after the imaginary time `2 π c / κ`.
* `properDistance_pos`, `cone_ratio_tendsto`, `no_cone_iff`, `no_cone_at_period`: in the
  imaginary-time geometry of the black hole, a small circle around the horizon has
  circumference over radius tending to `P κ / c` when imaginary time has period `P`. There is
  no cone point at the horizon exactly when this limit is `2 π`, that is when `P = 2 π c / κ`.
* `hawking_temperature_of_no_cone`: if the period of imaginary time leaves no cone point,
  then with fact 2 the temperature is Hawking's. That the state of the fields has this period,
  the state that is regular at the horizon, is taken as given.
-/

namespace FromAxioms.Unruh

open scoped Real
open FromAxioms.Horizon (obsX obsT)

/-! ## The accelerated worldline -/

/-- The interval between two events on the worldline of an observer with steady acceleration
`a`, at the clock readings `τ` and `τ'`. It is the squared distance minus the squared
light-travel time. -/
noncomputable def interval (c a τ τ' : ℝ) : ℝ :=
  (obsX c a τ - obsX c a τ') ^ 2 - (c * (obsT c a τ - obsT c a τ')) ^ 2

/-- **The interval along the worldline.** It depends only on the difference of the two clock
readings, and it is never positive. -/
theorem interval_eq (c a τ τ' : ℝ) :
    interval c a τ τ' = -(4 * c ^ 4 / a ^ 2 * Real.sinh (a * (τ - τ') / (2 * c)) ^ 2) := by
  unfold interval obsX obsT
  have h1 := Real.cosh_sq (a * τ / c)
  have h2 := Real.cosh_sq (a * τ' / c)
  have h3 := Real.cosh_sub (a * τ / c) (a * τ' / c)
  have h4 : a * τ / c - a * τ' / c = 2 * (a * (τ - τ') / (2 * c)) := by ring
  rw [h4] at h3
  have h5 := Real.cosh_two_mul (a * (τ - τ') / (2 * c))
  have h6 := Real.cosh_sq (a * (τ - τ') / (2 * c))
  linear_combination (c ^ 2 / a) ^ 2 * h1 + (c ^ 2 / a) ^ 2 * h2 + 2 * (c ^ 2 / a) ^ 2 * h3
    - 2 * (c ^ 2 / a) ^ 2 * h5 - 2 * (c ^ 2 / a) ^ 2 * h6

/-- The same in units with `c = 1`. -/
theorem interval_natural_units (a τ τ' : ℝ) :
    interval 1 a τ τ' = -(4 / a ^ 2 * Real.sinh (a * (τ - τ') / 2) ^ 2) := by
  rw [interval_eq]
  norm_num

/-- The interval is negative or zero. Two events on a worldline can always signal to each
other. -/
theorem interval_nonpos (c a τ τ' : ℝ) : interval c a τ τ' ≤ 0 := by
  rw [interval_eq]
  have : 0 ≤ 4 * c ^ 4 / a ^ 2 * Real.sinh (a * (τ - τ') / (2 * c)) ^ 2 := by positivity
  linarith

/-- For two different clock readings the interval is strictly negative. So dividing by it,
as fact 1 does, is an honest division. -/
theorem interval_neg (c a τ τ' : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) (hτ : τ ≠ τ') :
    interval c a τ τ' < 0 := by
  rw [interval_eq]
  have hx : a * (τ - τ') / (2 * c) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hτ)) (mul_ne_zero two_ne_zero hc)
  have hs : Real.sinh (a * (τ - τ') / (2 * c)) ≠ 0 := by
    rwa [Ne, Real.sinh_eq_zero]
  have h : 0 < 4 * c ^ 4 / a ^ 2 * Real.sinh (a * (τ - τ') / (2 * c)) ^ 2 := by positivity
  linarith

/-! ## The two-point function on the worldline -/

/-- The two-point function of empty space, read along the accelerated worldline, as a
function of the difference `s` of the two clock readings. The difference is allowed to be
complex, so that imaginary time makes sense. -/
noncomputable def vacuumOnWorldline (c a : ℝ) (s : ℂ) : ℂ :=
  -((a : ℂ) ^ 2 / (16 * (π : ℂ) ^ 2 * (c : ℂ) ^ 4)) / Complex.sinh (a * s / (2 * c)) ^ 2

/-- **Fact 1 on the worldline.** For real clock readings, `1 / (4 π² · interval)` is the
function `vacuumOnWorldline` of their difference. By `interval_neg` the division is honest
whenever the two readings differ. -/
theorem vacuumOnWorldline_eq_interval (c a τ τ' : ℝ) :
    ((1 / (4 * π ^ 2 * interval c a τ τ') : ℝ) : ℂ)
      = vacuumOnWorldline c a ((τ - τ' : ℝ) : ℂ) := by
  rw [interval_eq]
  unfold vacuumOnWorldline
  push_cast
  generalize Complex.sinh ((a : ℂ) * ((τ : ℂ) - (τ' : ℂ)) / (2 * (c : ℂ))) = S
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hS : S = 0
  · simp [hS]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

/-- In units with `c = 1` the function is `-(a² / (16 π²)) / sinh² (a s / 2)`. -/
theorem vacuumOnWorldline_natural_units (a : ℝ) (s : ℂ) :
    vacuumOnWorldline 1 a s
      = -((a : ℂ) ^ 2 / (16 * (π : ℂ) ^ 2)) / Complex.sinh (a * s / 2) ^ 2 := by
  unfold vacuumOnWorldline
  norm_num

/-- The function is even. -/
theorem vacuumOnWorldline_neg (c a : ℝ) (s : ℂ) :
    vacuumOnWorldline c a (-s) = vacuumOnWorldline c a s := by
  unfold vacuumOnWorldline
  have h : (a : ℂ) * (-s) / (2 * (c : ℂ)) = -((a : ℂ) * s / (2 * (c : ℂ))) := by ring
  rw [h, Complex.sinh_neg, neg_sq]

/-- **The function repeats in imaginary time.** Its period is `2 π c / a`. -/
theorem vacuumOnWorldline_periodic (c a : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) (s : ℂ) :
    vacuumOnWorldline c a (s + ((2 * π * c / a : ℝ) : ℂ) * Complex.I)
      = vacuumOnWorldline c a s := by
  unfold vacuumOnWorldline
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h : (a : ℂ) * (s + ((2 * π * c / a : ℝ) : ℂ) * Complex.I) / (2 * (c : ℂ))
      = (a : ℂ) * s / (2 * (c : ℂ)) + (π : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.sinh_add_pi_mul_I, neg_sq]

/-- The same statement for a step back in imaginary time, joined with evenness. This is the
form in which the KMS condition is usually written. -/
theorem vacuumOnWorldline_kms (c a : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) (s : ℂ) :
    vacuumOnWorldline c a (s - ((2 * π * c / a : ℝ) : ℂ) * Complex.I)
      = vacuumOnWorldline c a (-s) := by
  have h := vacuumOnWorldline_periodic c a hc ha (s - ((2 * π * c / a : ℝ) : ℂ) * Complex.I)
  rw [sub_add_cancel] at h
  rw [vacuumOnWorldline_neg, ← h]

/-- The complex `sinh` at `x + i θ`, split into its real and imaginary parts. -/
theorem sinh_add_mul_I (x θ : ℝ) :
    Complex.sinh ((x : ℂ) + (θ : ℂ) * Complex.I)
      = ((Real.sinh x * Real.cos θ : ℝ) : ℂ)
        + ((Real.cosh x * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

/-- A shift by `θ` in the imaginary direction changes `sinh²` at every real point, unless
`sin θ = 0`. -/
theorem sinh_sq_shift_ne (x θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    Complex.sinh ((x : ℂ) + (θ : ℂ) * Complex.I) ^ 2 ≠ Complex.sinh (x : ℂ) ^ 2 := by
  intro h
  obtain ⟨A, hA⟩ : ∃ A, A = Real.sinh x * Real.cos θ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Real.cosh x * Real.sin θ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh x := ⟨_, rfl⟩
  have hs0 : Complex.sinh (x : ℂ) = (S : ℂ) := by rw [hS, Complex.ofReal_sinh]
  rw [sinh_add_mul_I, ← hA, ← hB, hs0] at h
  have hre := congrArg Complex.re h
  simp [pow_two] at hre
  rw [hA, hB, hS] at hre
  have hC := Real.cosh_sq x
  have hcs := Real.sin_sq_add_cos_sq θ
  have hzero : Real.sin θ ^ 2 * (2 * Real.sinh x ^ 2 + 1) = 0 := by
    linear_combination (-1 : ℝ) * hre + Real.sinh x ^ 2 * hcs - Real.sin θ ^ 2 * hC
  have hpos : 0 < Real.sin θ ^ 2 * (2 * Real.sinh x ^ 2 + 1) := by positivity
  linarith

/-- The complex `sinh` has no zero at `x + i θ` when `sin θ ≠ 0`. -/
theorem sinh_shift_ne_zero (x θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    Complex.sinh ((x : ℂ) + (θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  obtain ⟨A, hA⟩ : ∃ A, A = Real.sinh x * Real.cos θ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Real.cosh x * Real.sin θ := ⟨_, rfl⟩
  rw [sinh_add_mul_I, ← hA, ← hB] at h
  have him := congrArg Complex.im h
  simp at him
  rw [hB] at him
  rcases mul_eq_zero.mp him with h0 | h0
  · exact absurd h0 (Real.cosh_pos x).ne'
  · exact hθ h0

/-- **No smaller period.** Take any real, nonzero difference `s` of clock readings and any
step `b` in imaginary time with `0 < b < 2 π c / a`. Both values of the function are
honest, with no division by zero, and they differ. So `2 π c / a` is the smallest period. -/
theorem vacuumOnWorldline_no_smaller_period (c a b : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hlt : b < 2 * π * c / a) (s : ℝ) (hs : s ≠ 0) :
    Complex.sinh ((a : ℂ) * (s : ℂ) / (2 * (c : ℂ))) ≠ 0 ∧
    Complex.sinh ((a : ℂ) * ((s : ℂ) + (b : ℂ) * Complex.I) / (2 * (c : ℂ))) ≠ 0 ∧
    vacuumOnWorldline c a ((s : ℂ) + (b : ℂ) * Complex.I)
      ≠ vacuumOnWorldline c a (s : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- the angle of the step lies strictly between 0 and π
  have hθ0 : 0 < a * b / (2 * c) := by positivity
  have hθπ : a * b / (2 * c) < π := by
    rw [div_lt_iff₀ (by positivity)]
    have := (lt_div_iff₀ ha).mp hlt
    nlinarith
  have hsin : Real.sin (a * b / (2 * c)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have harg : (a : ℂ) * ((s : ℂ) + (b : ℂ) * Complex.I) / (2 * (c : ℂ))
      = ((a * s / (2 * c) : ℝ) : ℂ) + ((a * b / (2 * c) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have harg0 : (a : ℂ) * (s : ℂ) / (2 * (c : ℂ)) = ((a * s / (2 * c) : ℝ) : ℂ) := by
    push_cast
    ring
  have hx : a * s / (2 * c) ≠ 0 := by
    have : a * s ≠ 0 := mul_ne_zero ha.ne' hs
    exact div_ne_zero this (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [harg0, ← Complex.ofReal_sinh]
    have : Real.sinh (a * s / (2 * c)) ≠ 0 := by
      intro h0
      rcases lt_or_gt_of_ne hx with h | h
      · have := Real.sinh_neg_iff.mpr h
        linarith
      · have := Real.sinh_pos_iff.mpr h
        linarith
    exact_mod_cast this
  · rw [harg]
    exact sinh_shift_ne_zero _ _ hsin
  · unfold vacuumOnWorldline
    rw [harg, harg0]
    intro h
    have hk : -((a : ℂ) ^ 2 / (16 * (π : ℂ) ^ 2 * (c : ℂ) ^ 4)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 ha')
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) (pow_ne_zero 4 hc')))
    rw [div_eq_mul_inv, div_eq_mul_inv] at h
    have h2 := inv_injective (mul_left_cancel₀ hk h)
    exact sinh_sq_shift_ne _ _ hsin h2

/-! ## The same function as a thermal one -/

/-- The two-point function of empty space for an observer at rest, as a function of the
difference `s` of two clock readings. By fact 1 it is `1 / (4 π² · interval)` with the
interval `-(c s)²`. -/
noncomputable def inertial (c : ℝ) (s : ℂ) : ℂ :=
  -(1 / (4 * (π : ℂ) ^ 2 * (c : ℂ) ^ 2 * s ^ 2))

/-- For an observer at rest the interval between clock readings `τ` and `τ'` is
`-(c (τ - τ'))²`, and fact 1 gives the function `inertial`. -/
theorem inertial_eq_interval (c τ τ' : ℝ) :
    ((1 / (4 * π ^ 2 * (0 ^ 2 - (c * (τ - τ')) ^ 2)) : ℝ) : ℂ)
      = inertial c ((τ - τ' : ℝ) : ℂ) := by
  unfold inertial
  push_cast
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hτ : (τ : ℂ) - (τ' : ℂ) = 0
  · simp [hτ]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

/-- The two-point function of a massless field at rest in a heat bath, when imaginary time
has the period `β`. Fact 2 says that this period means the temperature `ħ / (k_B β)`. -/
noncomputable def thermal (c β : ℝ) (s : ℂ) : ℂ :=
  -(1 / (4 * (c : ℂ) ^ 2 * (β : ℂ) ^ 2)) / Complex.sinh ((π : ℂ) * s / (β : ℂ)) ^ 2

/-- **Empty space, seen with acceleration `a`, is a heat bath.** The function on the
accelerated worldline equals the thermal function with the period `2 π c / a`, for every
complex difference of clock readings. -/
theorem vacuumOnWorldline_eq_thermal (c a : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) (s : ℂ) :
    vacuumOnWorldline c a s = thermal c (2 * π * c / a) s := by
  unfold vacuumOnWorldline thermal
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (π : ℂ) * s / ((2 * π * c / a : ℝ) : ℂ) = (a : ℂ) * s / (2 * (c : ℂ)) := by
    push_cast
    field_simp
  have h2 : (1 : ℂ) / (4 * (c : ℂ) ^ 2 * ((2 * π * c / a : ℝ) : ℂ) ^ 2)
      = (a : ℂ) ^ 2 / (16 * (π : ℂ) ^ 2 * (c : ℂ) ^ 4) := by
    push_cast
    field_simp
    ring
  rw [h1, h2]

/-! ## The thermal function as a sum over images -/

/-- The sum of `1 / (z + n)²` over all integers `n` is `π² / sin² (π z)`, for `z` above the
real axis. It is the derivative of the series for the cotangent in Lean's library. -/
theorem sum_inv_sq (z : ℂ) (hz : 0 < z.im) :
    ∑' n : ℤ, 1 / (z + (n : ℂ)) ^ 2 = (π : ℂ) ^ 2 / Complex.sin ((π : ℂ) * z) ^ 2 := by
  have hz' : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
  have hsin : Complex.sin ((π : ℂ) * z) ≠ 0 :=
    sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement ⟨z, hz⟩)
  have key := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hz'
  rw [iteratedDerivWithin_one,
    derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz'] at key
  have hlin : HasDerivAt (fun x : ℂ => (π : ℂ) * x) (π : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (π : ℂ)
  have hcos := (Complex.hasDerivAt_cos ((π : ℂ) * z)).comp z hlin
  have hsn := (Complex.hasDerivAt_sin ((π : ℂ) * z)).comp z hlin
  have hcot : HasDerivAt (fun x : ℂ => (π : ℂ) * Complex.cot ((π : ℂ) * x))
      (-((π : ℂ) ^ 2 / Complex.sin ((π : ℂ) * z) ^ 2)) z := by
    have h := (hcos.div hsn hsin).const_mul (π : ℂ)
    have hfun : (fun x : ℂ => (π : ℂ) * Complex.cot ((π : ℂ) * x))
        = fun x => (π : ℂ) * ((Complex.cos ∘ fun x : ℂ => (π : ℂ) * x) x
            / (Complex.sin ∘ fun x : ℂ => (π : ℂ) * x) x) := by
      funext x
      simp [Complex.cot_eq_cos_div_sin]
    rw [hfun]
    refine h.congr_deriv ?_
    have hsc := Complex.sin_sq_add_cos_sq ((π : ℂ) * z)
    simp only [Function.comp_apply]
    field_simp
    linear_combination (-1 : ℂ) * hsc
  rw [hcot.deriv] at key
  have key2 : -((π : ℂ) ^ 2 / Complex.sin ((π : ℂ) * z) ^ 2)
      = -(∑' n : ℤ, 1 / (z + (n : ℂ)) ^ 2) := by
    simpa using key
  exact (neg_injective key2).symm

/-- **The thermal function is a sum over images.** Take the function seen by an observer at
rest in empty space, and add up its copies shifted by every whole multiple of `β` in
imaginary time. The result is the thermal function with the period `β`. It is stated for
differences of clock readings with a positive real part. -/
theorem thermal_eq_sum_of_images (c β : ℝ) (hc : c ≠ 0) (hβ : 0 < β) (s : ℂ) (hs : 0 < s.re) :
    thermal c β s = ∑' n : ℤ, inertial c (s - (n : ℂ) * (β : ℂ) * Complex.I) := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Complex.I * s / (β : ℂ) := ⟨_, rfl⟩
  have hzim : 0 < z.im := by
    have h : z.im = s.re / β := by
      rw [hz, Complex.div_ofReal_im]
      simp
    rw [h]
    positivity
  have hterm : ∀ n : ℤ, inertial c (s - (n : ℂ) * (β : ℂ) * Complex.I)
      = (1 / (4 * (π : ℂ) ^ 2 * (c : ℂ) ^ 2 * (β : ℂ) ^ 2)) * (1 / (z + (n : ℂ)) ^ 2) := by
    intro n
    unfold inertial
    have h : s - (n : ℂ) * (β : ℂ) * Complex.I = -(Complex.I * (β : ℂ)) * (z + (n : ℂ)) := by
      rw [hz]
      field_simp
      linear_combination s * Complex.I_sq
    rw [h, mul_pow, neg_sq, mul_pow, Complex.I_sq]
    by_cases h0 : z + (n : ℂ) = 0
    · simp [h0]
    field_simp
  simp_rw [hterm]
  rw [tsum_mul_left, sum_inv_sq z hzim]
  unfold thermal
  have hsin : Complex.sin ((π : ℂ) * z)
      = Complex.sinh ((π : ℂ) * s / (β : ℂ)) * Complex.I := by
    rw [← Complex.sin_mul_I]
    congr 1
    rw [hz]
    field_simp
  rw [hsin, mul_pow, Complex.I_sq]
  by_cases hS : Complex.sinh ((π : ℂ) * s / (β : ℂ)) = 0
  · simp [hS]
  field_simp

/-- The complex `sinh` has no zero to the right of the imaginary axis. -/
theorem sinh_ne_zero_of_re_pos (w : ℂ) (hw : 0 < w.re) : Complex.sinh w ≠ 0 := by
  intro h
  have h1 : Complex.sin (w * Complex.I) = 0 := by rw [Complex.sin_mul_I, h, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h1
  have h2 := congrArg Complex.im hk
  simp at h2
  linarith

/-- **The sum over images converges, and its value is the thermal function.** -/
theorem hasSum_images (c β : ℝ) (hc : c ≠ 0) (hβ : 0 < β) (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun n : ℤ => inertial c (s - (n : ℂ) * (β : ℂ) * Complex.I)) (thermal c β s) := by
  have hsum : Summable fun n : ℤ => inertial c (s - (n : ℂ) * (β : ℂ) * Complex.I) := by
    by_contra h
    have h0 := tsum_eq_zero_of_not_summable h
    rw [← thermal_eq_sum_of_images c β hc hβ s hs] at h0
    have hw : 0 < ((π : ℂ) * s / (β : ℂ)).re := by
      rw [Complex.div_ofReal_re, Complex.re_ofReal_mul]
      have := Real.pi_pos
      positivity
    have hS := sinh_ne_zero_of_re_pos _ hw
    have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    unfold thermal at h0
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · have h2 : (1 : ℂ) / (4 * (c : ℂ) ^ 2 * (β : ℂ) ^ 2) ≠ 0 :=
        one_div_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc')) (pow_ne_zero 2 hβ'))
      exact h2 (neg_eq_zero.mp h1)
    · exact hS ((pow_eq_zero_iff two_ne_zero).mp h1)
  rw [thermal_eq_sum_of_images c β hc hβ s hs]
  exact hsum.hasSum

/-- The two results joined. For an observer with acceleration `a`, empty space gives the sum
over images of the function seen at rest, with the images `2 π c / a` apart in imaginary
time. -/
theorem vacuumOnWorldline_eq_sum_of_images (c a : ℝ) (hc : 0 < c) (ha : 0 < a) (s : ℂ)
    (hs : 0 < s.re) :
    vacuumOnWorldline c a s
      = ∑' n : ℤ, inertial c (s - (n : ℂ) * ((2 * π * c / a : ℝ) : ℂ) * Complex.I) := by
  rw [vacuumOnWorldline_eq_thermal c a hc.ne' ha.ne' s]
  exact thermal_eq_sum_of_images c (2 * π * c / a) hc.ne' (by positivity) s hs

/-! ## From the period to the temperature -/

/-- Fact 2 as a formula. A period `P` of imaginary time means the temperature
`ħ / (k_B P)`. -/
noncomputable def kmsTemperature (hbar kB P : ℝ) : ℝ := hbar / (kB * P)

/-- **Unruh's temperature.** The period `2 π c / a` means the temperature
`ħ a / (2 π c k_B)`. This is the temperature used in `FromAxioms.Horizon.heat_per_area`. -/
theorem unruh_temperature (hbar c kB a : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) (hk : kB ≠ 0) :
    kmsTemperature hbar kB (2 * π * c / a) = hbar * a / (2 * π * c * kB) := by
  unfold kmsTemperature
  have hπ := Real.pi_ne_zero
  field_simp

/-! ## The same temperature from the modes -/

/-- A mode `x ^ (i μ)` on the far side of the horizon, where `x` is negative. Its size is
`e ^ (-π μ)`. Lean's power of a negative number passes around zero by the angle `π`. See
`norm_continued_mode` for the other way around. -/
theorem norm_cpow_I_of_neg (x μ : ℝ) (hx : 0 < x) :
    ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖ = Real.exp (-(π * μ)) := by
  have hz : ((-x : ℝ) : ℂ) ≠ 0 := by
    have : (-x : ℝ) ≠ 0 := neg_ne_zero.mpr hx.ne'
    exact_mod_cast this
  rw [Complex.norm_cpow_of_ne_zero hz, Complex.arg_ofReal_of_neg (by linarith)]
  simp [Real.exp_neg]

/-- The same mode on the near side, where `x` is positive. Its size is 1. -/
theorem norm_cpow_I_of_pos (x μ : ℝ) (hx : 0 < x) :
    ‖((x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- The same for any way of passing around zero. Write `L` for the logarithm of the distance
from the horizon. Continuing the mode by the angle `θ` multiplies its size by `e ^ (-θ μ)`.
The angle `π` gives `e ^ (-π μ)` and the angle `-π` gives `e ^ (π μ)`. Either way the two
sides differ in size by the factor `e ^ (π μ)`. Which side is the small one is part of
fact 3. -/
theorem norm_continued_mode (L μ θ : ℝ) :
    ‖Complex.exp (Complex.I * (μ : ℂ) * ((L : ℂ) + (θ : ℂ) * Complex.I))‖
      = Real.exp (-(θ * μ)) := by
  have h : (Complex.I * (μ : ℂ) * ((L : ℂ) + (θ : ℂ) * Complex.I)).re = -(θ * μ) := by
    simp [Complex.mul_re, Complex.add_re, mul_comm]
  rw [Complex.norm_exp, h]

/-- **The weight across the horizon.** The squared size of the mode on the far side is
`e ^ (-2 π μ)` times its squared size on the near side. -/
theorem mode_weight_ratio (x μ : ℝ) (hx : 0 < x) :
    ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖ ^ 2
      = Real.exp (-(2 * π * μ)) * ‖((x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖ ^ 2 := by
  rw [norm_cpow_I_of_neg x μ hx, norm_cpow_I_of_pos x μ hx, ← Real.exp_nat_mul]
  norm_num
  ring_nf

/-- **Planck's law from the two coefficients.** If `α² - β² = 1` and
`β² = e ^ (-2 π ω / a) α²`, then
`β² = 1 / (e ^ (2 π ω / a) - 1)`. By fact 3 this is the number of quanta of frequency `ω`
that the observer counts. It is Planck's law at the temperature `a / (2 π)`, in units with
`ħ = c = k_B = 1`. The assumptions can be met, see `bogoliubov_exists`.

The second hypothesis is the Boltzmann factor at that temperature, so this theorem alone
does not explain where the temperature comes from. `planck_at_unruh_from_modes` derives the
ratio from the mode. -/
theorem planck_from_bogoliubov (α β ω a : ℝ) (ha : 0 < a) (hω : 0 < ω)
    (h1 : α ^ 2 - β ^ 2 = 1) (h2 : β ^ 2 = Real.exp (-(2 * π * ω / a)) * α ^ 2) :
    β ^ 2 = 1 / (Real.exp (2 * π * ω / a) - 1) := by
  have hpos : 0 < 2 * π * ω / a := by positivity
  have hE : 1 < Real.exp (2 * π * ω / a) := Real.one_lt_exp_iff.mpr hpos
  have hinv : Real.exp (-(2 * π * ω / a)) * Real.exp (2 * π * ω / a) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : β ^ 2 * Real.exp (2 * π * ω / a) = α ^ 2 := by
    rw [h2]
    linear_combination α ^ 2 * hinv
  rw [eq_div_iff (by linarith)]
  linear_combination h3 + h1

/-- The assumptions of `planck_from_bogoliubov` can be met. -/
theorem bogoliubov_exists (ω a : ℝ) (ha : 0 < a) (hω : 0 < ω) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 - β ^ 2 = 1 ∧
      β ^ 2 = Real.exp (-(2 * π * ω / a)) * α ^ 2 := by
  have hpos : 0 < 2 * π * ω / a := by positivity
  have hE : 1 < Real.exp (2 * π * ω / a) := Real.one_lt_exp_iff.mpr hpos
  have hneg : Real.exp (-(2 * π * ω / a)) = 1 / Real.exp (2 * π * ω / a) := by
    rw [Real.exp_neg, one_div]
  rw [hneg]
  generalize Real.exp (2 * π * ω / a) = E at hE
  have hE1 : 0 < E - 1 := by linarith
  have hE0 : 0 < E := by linarith
  refine ⟨√(E / (E - 1)), √(1 / (E - 1)), Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt (div_pos hE0 hE1).le, Real.sq_sqrt (one_div_pos.mpr hE1).le]
    field_simp
  · rw [Real.sq_sqrt (div_pos hE0 hE1).le, Real.sq_sqrt (one_div_pos.mpr hE1).le]
    field_simp

/-- **Planck's law straight from the mode.** Take the mode `x ^ (i μ)` on both sides of the
horizon, with one common factor `N`. Let `α` be its size on the near side and `β` its size
on the far side. If `α² - β² = 1`, then `β² = 1 / (e ^ (2 π μ) - 1)`. -/
theorem planck_from_modes (x μ N : ℝ) (hx : 0 < x) (hμ : 0 < μ)
    (hnorm : (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2
      - (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2 = 1) :
    (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2
      = 1 / (Real.exp (2 * π * μ) - 1) := by
  have h2 : (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2
      = Real.exp (-(2 * π * μ / 1))
        * (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2 := by
    rw [mul_pow, mul_pow, mode_weight_ratio x μ hx, div_one]
    ring
  have h := planck_from_bogoliubov _ _ μ 1 one_pos hμ hnorm h2
  rwa [div_one] at h

/-- The exponent in Planck's law at Unruh's temperature, in ordinary units. -/
theorem planck_exponent (hbar c kB a ω : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) (hk : kB ≠ 0)
    (ha : a ≠ 0) :
    hbar * ω / (kB * kmsTemperature hbar kB (2 * π * c / a)) = 2 * π * (c * ω) / a := by
  rw [unruh_temperature hbar c kB a hc ha hk]
  have hπ := Real.pi_ne_zero
  field_simp

/-- **Planck's law at Unruh's temperature, in ordinary units.** Suppose the weight across the
horizon for a mode of frequency `ω` is `e ^ (-2 π c ω / a)`, the hypothesis `h2`. Then the
number of quanta is `1 / (e ^ (ħ ω / (k_B T)) - 1)` with `T` the temperature of
`unruh_temperature`. `planck_at_unruh_from_modes` proves the same with `h2` taken from the
mode. -/
theorem planck_at_unruh_temperature (hbar c kB a ω α β : ℝ) (hh : 0 < hbar) (hc : 0 < c)
    (hk : 0 < kB) (ha : 0 < a) (hω : 0 < ω) (h1 : α ^ 2 - β ^ 2 = 1)
    (h2 : β ^ 2 = Real.exp (-(2 * π * (c * ω) / a)) * α ^ 2) :
    β ^ 2
      = 1 / (Real.exp (hbar * ω / (kB * kmsTemperature hbar kB (2 * π * c / a))) - 1) := by
  rw [planck_exponent hbar c kB a ω hh.ne' hc.ne' hk.ne' ha.ne']
  exact planck_from_bogoliubov α β (c * ω) a ha (by positivity) h1 h2

/-! ## Black holes -/

/-- The factor `f r = 1 - r_s / r` in the geometry outside a black hole whose horizon has
the radius `r_s`. A clock that hovers at the radius `r` runs slow by the factor `√(f r)`. -/
noncomputable def lapse (rs r : ℝ) : ℝ := 1 - rs / r

/-- The factor vanishes at the horizon. -/
theorem lapse_horizon (rs : ℝ) (hrs : rs ≠ 0) : lapse rs rs = 0 := by
  unfold lapse
  rw [div_self hrs, sub_self]

/-- The slope of the factor is `r_s / r²`. -/
theorem lapse_hasDerivAt (rs r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (lapse rs) (rs / r ^ 2) r := by
  have h := ((hasDerivAt_inv hr).const_mul rs).const_sub 1
  have hfun : lapse rs = fun x => 1 - rs * x⁻¹ := by
    funext x
    simp [lapse, div_eq_mul_inv]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

/-- The surface gravity of a black hole: `c² f'(r_s) / 2`. It plays the part that the
acceleration `a` plays for the accelerated observer. `near_horizon_limit` shows why. -/
noncomputable def surfaceGravity (c rs : ℝ) : ℝ := c ^ 2 * deriv (lapse rs) rs / 2

/-- The surface gravity is `c² / (2 r_s)`. -/
theorem surfaceGravity_eq (c rs : ℝ) (hrs : rs ≠ 0) :
    surfaceGravity c rs = c ^ 2 / (2 * rs) := by
  unfold surfaceGravity
  rw [(lapse_hasDerivAt rs rs hrs).deriv]
  field_simp

/-- **The surface gravity of a black hole of mass `M`** is `c⁴ / (4 G M)`. Its horizon has
the radius `2 G M / c²`. -/
theorem surfaceGravity_schwarzschild (G c M : ℝ) (hG : 0 < G) (hc : 0 < c) (hM : 0 < M) :
    surfaceGravity c (2 * G * M / c ^ 2) = c ^ 4 / (4 * G * M) := by
  rw [surfaceGravity_eq _ _ (by positivity)]
  field_simp
  ring

/-- **Hawking's temperature.** Put the surface gravity in the place of the acceleration.
The period of imaginary time is `2 π c / κ`, and the temperature that goes with it is
`ħ c³ / (8 π G M k_B)`, the formula of `FromAxioms.Scales.temperature`.

This theorem only evaluates fact 2 at the period `2 π c / κ`. Why the period is `2 π c / κ`
is `hawking_temperature_of_no_cone`: it is the one period with no cone point at the horizon
of the imaginary-time geometry. -/
theorem hawking_temperature (G hbar c kB M : ℝ) (hG : 0 < G) (hc : 0 < c) (hk : 0 < kB)
    (hM : 0 < M) :
    kmsTemperature hbar kB (2 * π * c / surfaceGravity c (2 * G * M / c ^ 2))
      = FromAxioms.Scales.temperature G hbar c kB M := by
  rw [surfaceGravity_schwarzschild G c M hG hc hM]
  unfold kmsTemperature FromAxioms.Scales.temperature
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The same temperature, written as Unruh's formula at the acceleration `κ`. -/
theorem hawking_temperature_eq_unruh (G hbar c kB M : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hk : 0 < kB) (hM : 0 < M) :
    hbar * surfaceGravity c (2 * G * M / c ^ 2) / (2 * π * c * kB)
      = FromAxioms.Scales.temperature G hbar c kB M := by
  rw [← hawking_temperature G hbar c kB M hG hc hk hM,
    unruh_temperature hbar c kB _ hc.ne' _ hk.ne']
  rw [surfaceGravity_schwarzschild G c M hG hc hM]
  positivity

/-! ## Near the horizon of a black hole -/

/-- The distance from the horizon to the radius `r`, measured with rulers along a line of
fixed time. -/
noncomputable def properDistance (rs r : ℝ) : ℝ :=
  √(r * (r - rs)) + rs * Real.log (√(r / rs) + √(r / rs - 1))

/-- The distance from the horizon to itself is zero. -/
theorem properDistance_horizon (rs : ℝ) (hrs : rs ≠ 0) : properDistance rs rs = 0 := by
  unfold properDistance
  simp [div_self hrs]

/-- The distance does not jump at the horizon. Together with `properDistance_horizon` and
`properDistance_hasDerivAt` this says that it is the stretched length, added up from the
horizon outward. -/
theorem properDistance_continuousAt (rs : ℝ) (hrs : rs ≠ 0) :
    ContinuousAt (properDistance rs) rs := by
  have h1 : ContinuousAt (fun r : ℝ => √(r * (r - rs))) rs :=
    (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_id.sub continuous_const))).continuousAt
  have h2 : ContinuousAt (fun r : ℝ => √(r / rs) + √(r / rs - 1)) rs :=
    ((Real.continuous_sqrt.comp (continuous_id.div_const rs)).add
      (Real.continuous_sqrt.comp
        ((continuous_id.div_const rs).sub continuous_const))).continuousAt
  have h3 : ContinuousAt (fun r : ℝ => Real.log (√(r / rs) + √(r / rs - 1))) rs := by
    refine h2.log ?_
    simp [div_self hrs]
  show ContinuousAt
    (fun r : ℝ => √(r * (r - rs)) + rs * Real.log (√(r / rs) + √(r / rs - 1))) rs
  exact h1.add (continuousAt_const.mul h3)

/-- A square root used twice below. -/
theorem sqrt_mul_sub (rs r : ℝ) (hrs : 0 < rs) (hr : rs < r) :
    √(r * (r - rs)) = rs * √(r / rs) * √(r / rs - 1) := by
  have hr0 : 0 < r := hrs.trans hr
  have hA : 0 ≤ r / rs := by positivity
  have hB : 0 ≤ r / rs - 1 := by
    rw [sub_nonneg, one_le_div hrs]
    exact hr.le
  have h : r * (r - rs) = (rs * √(r / rs) * √(r / rs - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    field_simp
  rw [h, Real.sqrt_sq (by positivity)]

/-- The rate of a hovering clock, `√(f r)`, in terms of the same square roots. -/
theorem sqrt_lapse (rs r : ℝ) (hrs : 0 < rs) (hr : rs < r) :
    √(lapse rs r) = √(r / rs - 1) / √(r / rs) := by
  have hr0 : 0 < r := hrs.trans hr
  have hA : 0 < r / rs := by positivity
  have hB : 0 ≤ r / rs - 1 := by
    rw [sub_nonneg, one_le_div hrs]
    exact hr.le
  have h : lapse rs r = (√(r / rs - 1) / √(r / rs)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB]
    unfold lapse
    field_simp
  rw [h, Real.sqrt_sq (by positivity)]

/-- **It is the proper distance.** Rulers near a black hole are stretched by the factor
`1 / √(f r)`. The function `properDistance` grows at exactly that rate, and it starts from
zero at the horizon. -/
theorem properDistance_hasDerivAt (rs r : ℝ) (hrs : 0 < rs) (hr : rs < r) :
    HasDerivAt (properDistance rs) (1 / √(lapse rs r)) r := by
  have hr0 : 0 < r := hrs.trans hr
  have hA : 0 < r / rs := by positivity
  have hB : 0 < r / rs - 1 := by
    rw [sub_pos, one_lt_div hrs]
    exact hr
  have hprod : 0 < r * (r - rs) := mul_pos hr0 (sub_pos.mpr hr)
  have d1 : HasDerivAt (fun x : ℝ => x * (x - rs)) (1 * (r - rs) + r * 1) r :=
    (hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const rs)
  have d1' := d1.sqrt hprod.ne'
  have d2 : HasDerivAt (fun x : ℝ => x / rs) (1 / rs) r := (hasDerivAt_id' r).div_const rs
  have d2' := d2.sqrt hA.ne'
  have d3 : HasDerivAt (fun x : ℝ => x / rs - 1) (1 / rs) r := d2.sub_const 1
  have d3' := d3.sqrt hB.ne'
  have hsum : 0 < √(r / rs) + √(r / rs - 1) := by positivity
  have d4 := (d2'.add d3').log hsum.ne'
  have d5 := d1'.add (d4.const_mul rs)
  have hfun : properDistance rs
      = fun x => √(x * (x - rs)) + rs * Real.log (√(x / rs) + √(x / rs - 1)) := rfl
  rw [hfun]
  refine d5.congr_deriv ?_
  simp only [Pi.add_apply]
  rw [sqrt_lapse rs r hrs hr, sqrt_mul_sub rs r hrs hr]
  obtain ⟨A, hAdef⟩ : ∃ A, A = √(r / rs) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = √(r / rs - 1) := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hAdef]
    exact Real.sqrt_pos.mpr hA
  have hBpos : 0 < B := by
    rw [hBdef]
    exact Real.sqrt_pos.mpr hB
  have hA2 : A ^ 2 = r / rs := by
    rw [hAdef]
    exact Real.sq_sqrt hA.le
  have hr_eq : r = rs * A ^ 2 := by
    rw [hA2]
    field_simp
  rw [← hAdef, ← hBdef]
  have hgoal : (1 * (rs * A ^ 2 - rs) + rs * A ^ 2 * 1) / (2 * (rs * A * B))
      + rs * ((1 / rs / (2 * A) + 1 / rs / (2 * B)) / (A + B)) = 1 / (B / A) := by
    field_simp
    ring
  rw [← hr_eq] at hgoal
  exact hgoal

/-- **Near the horizon the geometry is the accelerated observer's.** Write `ρ` for the
proper distance from the horizon. As `ρ` shrinks, `f r / ρ²` tends to `1 / (4 r_s²)`. So
close to the horizon `f r` is `(κ ρ / c²)²` with `κ = c² / (2 r_s)`, the surface gravity.
That is the clock rate seen by an observer with steady acceleration, at the distance `ρ`
from their own horizon. -/
theorem near_horizon_limit (rs : ℝ) (hrs : 0 < rs) :
    Filter.Tendsto (fun r => lapse rs r / properDistance rs r ^ 2)
      (nhdsWithin rs (Set.Ioi rs)) (nhds (1 / (4 * rs ^ 2))) := by
  have hslope : Filter.Tendsto (slope Real.arsinh 0) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arsinh 0)
    simpa using h
  have hGlim : Filter.Tendsto
      (fun u : ℝ => 1 / ((1 + u ^ 2) * rs ^ 2 * (√(1 + u ^ 2) + slope Real.arsinh 0 u) ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (4 * rs ^ 2))) := by
    have h1 : Filter.Tendsto (fun u : ℝ => (1 + u ^ 2) * rs ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds ((1 + 0 ^ 2) * rs ^ 2)) :=
      (((continuous_const.add (continuous_pow 2)).mul
        continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun u : ℝ => √(1 + u ^ 2)) (nhdsWithin 0 {0}ᶜ)
        (nhds (√(1 + 0 ^ 2))) :=
      ((Real.continuous_sqrt.comp
        (continuous_const.add (continuous_pow 2))).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
    have h3 := h1.mul ((h2.add hslope).pow 2)
    have h4 : (1 + (0 : ℝ) ^ 2) * rs ^ 2 * (√(1 + 0 ^ 2) + 1) ^ 2 = 4 * rs ^ 2 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_one]
      ring
    rw [h4] at h3
    exact tendsto_const_nhds.div h3 (by positivity)
  have htlim : Filter.Tendsto (fun r : ℝ => √(r / rs - 1)) (nhdsWithin rs (Set.Ioi rs))
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : ℝ => √(r / rs - 1)) :=
        Real.continuous_sqrt.comp ((continuous_id.div_const rs).sub continuous_const)
      have h := hcont.continuousAt.tendsto (x := rs)
      have h0 : √(rs / rs - 1) = 0 := by simp [div_self hrs.ne']
      rw [h0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun r hr => ?_
      have h : 0 < r / rs - 1 := by
        rw [sub_pos, one_lt_div hrs]
        exact hr
      exact (Real.sqrt_pos.mpr h).ne'
  refine (hGlim.comp htlim).congr' ?_
  refine eventually_nhdsWithin_of_forall fun r hr => ?_
  have hr' : rs < r := hr
  have hr0 : 0 < r := hrs.trans hr'
  have hA : 0 < r / rs := by positivity
  have hB : 0 < r / rs - 1 := by
    rw [sub_pos, one_lt_div hrs]
    exact hr'
  have hroot := sqrt_mul_sub rs r hrs hr'
  have hlap := sqrt_lapse rs r hrs hr'
  obtain ⟨A, hAdef⟩ : ∃ A, A = √(r / rs) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = √(r / rs - 1) := ⟨_, rfl⟩
  rw [← hAdef, ← hBdef] at hroot hlap
  have hApos : 0 < A := by
    rw [hAdef]
    exact Real.sqrt_pos.mpr hA
  have hBpos : 0 < B := by
    rw [hBdef]
    exact Real.sqrt_pos.mpr hB
  have hA2 : A ^ 2 = r / rs := by
    rw [hAdef]
    exact Real.sq_sqrt hA.le
  have hB2 : B ^ 2 = r / rs - 1 := by
    rw [hBdef]
    exact Real.sq_sqrt hB.le
  have h1B : 1 + B ^ 2 = A ^ 2 := by
    rw [hA2, hB2]
    ring
  have hA1 : √(1 + B ^ 2) = A := by
    rw [h1B]
    exact Real.sqrt_sq hApos.le
  have hslopeB : slope Real.arsinh 0 B = Real.log (A + B) / B := by
    rw [slope_def_field, Real.arsinh_zero, sub_zero, sub_zero, Real.arsinh, hA1, add_comm]
  have hρ : properDistance rs r = rs * A * B + rs * Real.log (A + B) := by
    unfold properDistance
    rw [hroot, ← hAdef, ← hBdef]
  have hlapse : lapse rs r = B ^ 2 / A ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ lapse rs r by
      unfold lapse
      rw [sub_nonneg, div_le_one hr0]
      exact hr'.le)
    rw [← h, hlap, div_pow]
  simp only [Function.comp_apply]
  rw [← hBdef, hA1, hslopeB, hlapse, hρ, h1B]
  generalize Real.log (A + B) = L
  have hfac : rs * A * B + rs * L = rs * B * (A + L / B) := by
    field_simp
  rw [hfac]
  generalize A + L / B = W
  by_cases hW : W = 0
  · simp [hW]
  · field_simp

/-- The same limit with the surface gravity in view: `f r / ρ²` tends to `(κ / c²)²`. -/
theorem near_horizon_surface_gravity (c rs : ℝ) (hc : 0 < c) (hrs : 0 < rs) :
    Filter.Tendsto (fun r => lapse rs r / properDistance rs r ^ 2)
      (nhdsWithin rs (Set.Ioi rs)) (nhds ((surfaceGravity c rs / c ^ 2) ^ 2)) := by
  have h : (surfaceGravity c rs / c ^ 2) ^ 2 = 1 / (4 * rs ^ 2) := by
    rw [surfaceGravity_eq c rs hrs.ne']
    field_simp
    ring
  rw [h]
  exact near_horizon_limit rs hrs

/-! ## Imaginary time closes up -/

/-- Near a horizon the geometry in imaginary time is `dρ² + (w ρ)² dτ²`, with `w = κ / c`.
That is a flat plane in polar coordinates, with `w τ` as the angle. This lemma checks the
claim: along any curve, the squared speed in the plane is `ρ'² + (w ρ)² τ'²`. -/
theorem euclidean_speed (w : ℝ) (ρ τ : ℝ → ℝ) (ρ' τ' l : ℝ) (hρ : HasDerivAt ρ ρ' l)
    (hτ : HasDerivAt τ τ' l) :
    ∃ x' y' : ℝ, HasDerivAt (fun l => ρ l * Real.cos (w * τ l)) x' l ∧
      HasDerivAt (fun l => ρ l * Real.sin (w * τ l)) y' l ∧
      x' ^ 2 + y' ^ 2 = ρ' ^ 2 + (w * ρ l) ^ 2 * τ' ^ 2 := by
  have hc := (hτ.const_mul w).cos
  have hs := (hτ.const_mul w).sin
  refine ⟨_, _, hρ.mul hc, hρ.mul hs, ?_⟩
  have h := Real.sin_sq_add_cos_sq (w * τ l)
  linear_combination (ρ' ^ 2 + (w * ρ l) ^ 2 * τ' ^ 2) * h

/-- The point of the plane comes back after the imaginary time `2 π / w`. -/
theorem euclidean_periodic (w ρ τ : ℝ) (hw : w ≠ 0) :
    (ρ * Real.cos (w * (τ + 2 * π / w)), ρ * Real.sin (w * (τ + 2 * π / w)))
      = (ρ * Real.cos (w * τ), ρ * Real.sin (w * τ)) := by
  have h : w * (τ + 2 * π / w) = w * τ + 2 * π := by field_simp
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **It comes back no sooner.** Away from the horizon, where `ρ ≠ 0`, no imaginary time
`T` with `0 < T < 2 π / w` brings the point back. This is a statement about the polar angle
only. It does not show that other periods leave a cone point at `ρ = 0`. That is
`no_cone_iff`, for the geometry of the black hole itself. -/
theorem euclidean_no_smaller_period (w ρ T : ℝ) (hw : 0 < w) (hρ : ρ ≠ 0) (hT : 0 < T)
    (hlt : T < 2 * π / w) :
    (ρ * Real.cos (w * T), ρ * Real.sin (w * T))
      ≠ (ρ * Real.cos (w * 0), ρ * Real.sin (w * 0)) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [mul_zero, Real.cos_zero, mul_one] at h1
  have hcos : Real.cos (w * T) = 1 := by
    have := mul_left_cancel₀ hρ (h1.trans (mul_one ρ).symm)
    exact this
  have hwT : 0 < w * T := by positivity
  have hwT2 : w * T < 2 * π := by
    have := (lt_div_iff₀ hw).mp hlt
    linarith
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hwT2).mp hcos
  linarith

/-! ## The ratio of the two coefficients, from the mode -/

/-- The light-cone coordinate `t - x / c` of the accelerated observer, scaled by `-a / c`, is
`e ^ (-a τ / c)`. It is positive on the observer's side of the horizon and would be negative
on the far side. -/
theorem null_coordinate (c a τ : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) :
    -(a * (obsT c a τ - obsX c a τ / c)) / c = Real.exp (-(a * τ / c)) := by
  unfold obsT obsX
  rw [Real.sinh_eq, Real.cosh_eq]
  field_simp
  ring

/-- **The observer's mode is a power of the light-cone coordinate.** A wave of frequency `ω`
in the observer's own time, `e ^ (-i ω τ)`, is `x ^ (i μ)` with `x` the scaled light-cone
coordinate of `null_coordinate` and `μ = c ω / a`. This is the mode to which
`mode_weight_ratio` applies. -/
theorem rindler_mode_eq_cpow (c a ω τ : ℝ) (hc : c ≠ 0) (ha : a ≠ 0) :
    Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ)))
      = ((-(a * (obsT c a τ - obsX c a τ / c)) / c : ℝ) : ℂ)
          ^ (Complex.I * ((c * ω / a : ℝ) : ℂ)) := by
  rw [null_coordinate c a τ hc ha]
  have hx : ((Real.exp (-(a * τ / c)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  rw [Complex.cpow_def_of_ne_zero hx, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  congr 1
  push_cast
  field_simp

/-- **The ratio of the two coefficients, from the mode.** Take the mode `x ^ (i μ)` with
`μ = c ω / a` and one common factor `N` on both sides of the horizon. Let `α` be its size on
the near side and `β` its size on the far side, continued by Lean's principal branch. Then
`β² = e ^ (-2 π c ω / a) α²`. This is the hypothesis `h2` of
`planck_at_unruh_temperature`, now proved. -/
theorem unruh_mode_ratio (c a ω x N : ℝ) (hx : 0 < x) :
    (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2
      = Real.exp (-(2 * π * (c * ω) / a))
        * (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2 := by
  rw [mul_pow, mul_pow, mode_weight_ratio x _ hx]
  rw [show 2 * π * (c * ω / a) = 2 * π * (c * ω) / a by ring]
  ring

/-- **Planck's law at Unruh's temperature, from the mode.** With `α` and `β` the sizes of the
mode `x ^ (i c ω / a)` on the two sides of the horizon, as in `unruh_mode_ratio`, and
`α² - β² = 1`, the number `β²` that fact 3 counts is `1 / (e ^ (ħ ω / (k_B T)) - 1)` with `T`
Unruh's temperature. No ratio of the coefficients is assumed. -/
theorem planck_at_unruh_from_modes (hbar c kB a ω x N : ℝ) (hh : 0 < hbar) (hc : 0 < c)
    (hk : 0 < kB) (ha : 0 < a) (hω : 0 < ω) (hx : 0 < x)
    (hnorm : (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2
      - (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2 = 1) :
    (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2
      = 1 / (Real.exp (hbar * ω / (kB * kmsTemperature hbar kB (2 * π * c / a))) - 1) :=
  planck_at_unruh_temperature hbar c kB a ω _ _ hh hc hk ha hω hnorm
    (unruh_mode_ratio c a ω x N hx)

/-- The normalization of `planck_at_unruh_from_modes` can be met. -/
theorem unruh_modes_normalizable (c a ω x : ℝ) (hc : 0 < c) (ha : 0 < a) (hω : 0 < ω)
    (hx : 0 < x) :
    ∃ N : ℝ, 0 < N ∧ (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2
      - (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2 = 1 := by
  rw [norm_cpow_I_of_pos x _ hx, norm_cpow_I_of_neg x _ hx]
  have hp : 0 < π * (c * ω / a) := by positivity
  have hE : Real.exp (-(π * (c * ω / a))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hE0 := Real.exp_pos (-(π * (c * ω / a)))
  generalize Real.exp (-(π * (c * ω / a))) = e at hE hE0
  have hd : 0 < 1 - e ^ 2 := by nlinarith
  refine ⟨1 / √(1 - e ^ 2), by positivity, ?_⟩
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hd.le, one_pow,
    ← mul_sub, one_div_mul_cancel hd.ne']

/-! ## Distance from the horizon -/

/-- The proper distance from the horizon is positive outside it. -/
theorem properDistance_pos (rs r : ℝ) (hrs : 0 < rs) (hr : rs < r) :
    0 < properDistance rs r := by
  unfold properDistance
  have h1 : 0 < √(r * (r - rs)) :=
    Real.sqrt_pos.mpr (mul_pos (hrs.trans hr) (sub_pos.mpr hr))
  have hA : 1 ≤ √(r / rs) := by
    rw [Real.one_le_sqrt]
    rw [one_le_div hrs]
    exact hr.le
  have h2 : 0 ≤ Real.log (√(r / rs) + √(r / rs - 1)) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (r / rs - 1)])
  have h3 : 0 ≤ rs * Real.log (√(r / rs) + √(r / rs - 1)) := mul_nonneg hrs.le h2
  linarith

/-! ## The period from the geometry of a black hole

In imaginary time `t = -i τ` the geometry outside a black hole is
`f r c² dτ² + dr² / f r`, with no sign change. Let `τ` repeat with the period `P`. A small
circle at the radius `r` around the horizon then has circumference `c √(f r) P` and radius
`properDistance rs r`. The geometry has no cone point at the horizon exactly when
circumference over radius tends to `2 π` there. This is the argument of Gibbons and Hawking.
-/

/-- **The cone angle at the horizon.** When imaginary time has the period `P`, circumference
over radius of small circles around the horizon tends to `P κ / c`, with `κ` the surface
gravity. -/
theorem cone_ratio_tendsto (c rs P : ℝ) (hc : 0 < c) (hrs : 0 < rs) :
    Filter.Tendsto (fun r => c * P * √(lapse rs r) / properDistance rs r)
      (nhdsWithin rs (Set.Ioi rs)) (nhds (P * surfaceGravity c rs / c)) := by
  have hκ : 0 ≤ surfaceGravity c rs / c ^ 2 := by
    rw [surfaceGravity_eq c rs hrs.ne']
    positivity
  have h1 := (near_horizon_surface_gravity c rs hc hrs).sqrt
  rw [Real.sqrt_sq hκ] at h1
  have h2 := h1.const_mul (c * P)
  have h3 : c * P * (surfaceGravity c rs / c ^ 2) = P * surfaceGravity c rs / c := by
    field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  refine eventually_nhdsWithin_of_forall fun r hr => ?_
  have hρ := properDistance_pos rs r hrs hr
  simp only
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hρ.le]
  ring

/-- **No cone point exactly at the period `2 π c / κ`.** The limit `P κ / c` of
`cone_ratio_tendsto` is `2 π` exactly when `P = 2 π c / κ`. -/
theorem no_cone_iff (c rs P : ℝ) (hc : 0 < c) (hrs : 0 < rs) :
    P * surfaceGravity c rs / c = 2 * π ↔ P = 2 * π * c / surfaceGravity c rs := by
  have hκ : 0 < surfaceGravity c rs := by
    rw [surfaceGravity_eq c rs hrs.ne']
    positivity
  constructor
  · intro h
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp

/-- At the period `2 π c / κ` the cone ratio tends to `2 π`. -/
theorem no_cone_at_period (c rs : ℝ) (hc : 0 < c) (hrs : 0 < rs) :
    Filter.Tendsto (fun r => c * (2 * π * c / surfaceGravity c rs) * √(lapse rs r)
        / properDistance rs r) (nhdsWithin rs (Set.Ioi rs)) (nhds (2 * π)) := by
  have h := cone_ratio_tendsto c rs (2 * π * c / surfaceGravity c rs) hc hrs
  rwa [(no_cone_iff c rs _ hc hrs).mpr rfl] at h

/-- **Hawking's temperature from a smooth horizon.** Suppose the period `P` of imaginary time
leaves no cone point at the horizon of a black hole of mass `M`. Then `P = 2 π c / κ`, and
with fact 2 the temperature is Hawking's. That the state of the fields has this period, the
state that is regular at the horizon, is taken as given. `no_cone_at_period` shows the
hypothesis can be met. -/
theorem hawking_temperature_of_no_cone (G hbar c kB M P : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hk : 0 < kB) (hM : 0 < M)
    (hP : Filter.Tendsto
      (fun r => c * P * √(lapse (2 * G * M / c ^ 2) r) / properDistance (2 * G * M / c ^ 2) r)
      (nhdsWithin (2 * G * M / c ^ 2) (Set.Ioi (2 * G * M / c ^ 2))) (nhds (2 * π))) :
    P = 2 * π * c / surfaceGravity c (2 * G * M / c ^ 2) ∧
      kmsTemperature hbar kB P = FromAxioms.Scales.temperature G hbar c kB M := by
  have hrs : 0 < 2 * G * M / c ^ 2 := by positivity
  have h := cone_ratio_tendsto c _ P hc hrs
  have heq := tendsto_nhds_unique h hP
  have hPeq := (no_cone_iff c _ P hc hrs).mp heq
  refine ⟨hPeq, ?_⟩
  rw [hPeq]
  exact hawking_temperature G hbar c kB M hG hc hk hM

end FromAxioms.Unruh
