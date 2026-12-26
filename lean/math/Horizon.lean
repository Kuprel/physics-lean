import Mathlib
import math.Irreducible

/-!
# The algebra inside Jacobson's argument

Part two of the page ends with Jacobson's argument. If every patch of horizon hides
information in proportion to its area, then matter must focus light rays by a definite
amount, and that focusing rule is Einstein's equation.

The argument has a geometric half and an algebraic half.

The geometric half says this. Take any light ray `k` through any point. The energy that flows
along `k` and the curvature along `k` stand in one fixed ratio: `R(k, k) = κ T(k, k)`.
That half needs the geometry of curved spacetime and is not proved in this file.
`Raychaudhuri.lean` proves it from geodesic deviation and the Clausius relation, and
`Rays.lean` derives geodesic deviation for the light rays of a smooth metric.

This file proves the algebraic half. A symmetric quantity that vanishes on every light ray is
a multiple of the metric. So `R(k, k) = κ T(k, k)` on all light rays gives `R - κ T = f g`.
That is Einstein's equation up to the one number `f` at each point.

## Main results

* `multiple_of_metric`: a symmetric form that vanishes on every light ray is a multiple of
  the metric.
* `vanishes_on_light_rays_iff`: the same with its converse.
* `einstein_up_to_metric`: if `R(k, k) = κ T(k, k)` for every light ray `k`, then `R - κ T`
  is a multiple of the metric. `light_ray_relation_iff` is the two-way version.
* `multiple_is_a_quarter_of_the_trace`: the multiple is fixed by the traces of `R` and `T`.
* `heat_per_area`: the temperature of a horizon times its entropy per unit area is
  `a c² / (8 π G)`. Planck's constant cancels, which is why the result is a classical law.
* `accelerating_observer_has_a_horizon`: no signal from behind the light ray `x = c t` ever
  reaches an observer with steady acceleration.
* `surface_gravity_is_redshifted_hover`: the number `c⁴ / (4 G M)` in Hawking's temperature is
  the surface gravity, the limit at the horizon of the hovering acceleration times the
  redshift factor. `hoverAcceleration_tendsto_atTop`: the hovering acceleration itself grows
  without bound there. The formula for the hovering acceleration is an input.

## What is still missing

In this file, two things. The geometric half, which is the subject of `Raychaudhuri.lean`.
And the last step, in which the conservation of energy fixes the number `f` up to one
constant of nature, the cosmological constant. That step rests on the identities of
curvature, which are the subject of `Curvature.lean`.
-/

namespace Theory.Horizon

open Matrix

/-! ## Forms and light rays -/

/-- The metric of special relativity for columns `(t, x, y, z)`. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The value of a form `S` on a direction `k`. The comments write it `S(k, k)`. -/
def quad (S : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) : ℝ := k ⬝ᵥ (S *ᵥ k)

/-- A light ray is a direction on which the metric gives zero. -/
def IsLightRay (k : Fin 4 → ℝ) : Prop := quad eta k = 0

/-- The value of a form on a direction, written out. -/
theorem quad_vec (S : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : ℝ) :
    quad S ![a, b, c, d] = a * (S 0 0 * a + S 0 1 * b + S 0 2 * c + S 0 3 * d)
      + b * (S 1 0 * a + S 1 1 * b + S 1 2 * c + S 1 3 * d)
      + c * (S 2 0 * a + S 2 1 * b + S 2 2 * c + S 2 3 * d)
      + d * (S 3 0 * a + S 3 1 * b + S 3 2 * c + S 3 3 * d) := by
  simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four]

/-- The direction `(a, b, c, d)` is a light ray exactly when `a² = b² + c² + d²`. -/
theorem lightRay_vec (a b c d : ℝ) :
    IsLightRay ![a, b, c, d] ↔ a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := by
  have key : quad eta ![a, b, c, d] = -a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [quad_vec]
    simp [eta]
    ring
  unfold IsLightRay
  rw [key]
  constructor <;> intro h <;> linarith

/-! ## A form that vanishes on every light ray -/

/-- **A symmetric form that vanishes on every light ray is a multiple of the metric.**
Nine light rays are enough to pin down all ten entries of the form: six along the axes and
three along the directions `(5, 3, 4, 0)`, `(5, 3, 0, 4)` and `(5, 0, 3, 4)`. -/
theorem multiple_of_metric (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S.IsSymm)
    (h : ∀ k, IsLightRay k → quad S k = 0) : S = (-(S 0 0)) • eta := by
  have ray : ∀ a b c d : ℝ, a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 →
      a * (S 0 0 * a + S 0 1 * b + S 0 2 * c + S 0 3 * d)
        + b * (S 1 0 * a + S 1 1 * b + S 1 2 * c + S 1 3 * d)
        + c * (S 2 0 * a + S 2 1 * b + S 2 2 * c + S 2 3 * d)
        + d * (S 3 0 * a + S 3 1 * b + S 3 2 * c + S 3 3 * d) = 0 := by
    intro a b c d habcd
    rw [← quad_vec]
    exact h _ ((lightRay_vec a b c d).mpr habcd)
  have s10 : S 1 0 = S 0 1 := hS.apply 0 1
  have s20 : S 2 0 = S 0 2 := hS.apply 0 2
  have s30 : S 3 0 = S 0 3 := hS.apply 0 3
  have s21 : S 2 1 = S 1 2 := hS.apply 1 2
  have s31 : S 3 1 = S 1 3 := hS.apply 1 3
  have s32 : S 3 2 = S 2 3 := hS.apply 2 3
  have a1 := ray 1 1 0 0 (by norm_num)
  have a2 := ray 1 (-1) 0 0 (by norm_num)
  have b1 := ray 1 0 1 0 (by norm_num)
  have b2 := ray 1 0 (-1) 0 (by norm_num)
  have c1 := ray 1 0 0 1 (by norm_num)
  have c2 := ray 1 0 0 (-1) (by norm_num)
  have d12 := ray 5 3 4 0 (by norm_num)
  have d13 := ray 5 3 0 4 (by norm_num)
  have d23 := ray 5 0 3 4 (by norm_num)
  have h01 : S 0 1 = 0 := by linarith
  have h02 : S 0 2 = 0 := by linarith
  have h03 : S 0 3 = 0 := by linarith
  have h11 : S 1 1 = -(S 0 0) := by linarith
  have h22 : S 2 2 = -(S 0 0) := by linarith
  have h33 : S 3 3 = -(S 0 0) := by linarith
  have h12 : S 1 2 = 0 := by linarith
  have h13 : S 1 3 = 0 := by linarith
  have h23 : S 2 3 = 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta, h01, h02, h03, h11, h22, h33, h12, h13, h23, s10, s20, s30, s21, s31, s32]

/-- The converse. Any multiple of the metric vanishes on every light ray. -/
theorem vanishes_on_light_rays (f : ℝ) (k : Fin 4 → ℝ) (hk : IsLightRay k) :
    quad (f • eta) k = 0 := by
  unfold IsLightRay quad at hk
  unfold quad
  rw [Matrix.smul_mulVec, dotProduct_smul, hk, smul_zero]

/-- A symmetric form vanishes on every light ray exactly when it is a multiple of the
metric. -/
theorem vanishes_on_light_rays_iff (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S.IsSymm) :
    (∀ k, IsLightRay k → quad S k = 0) ↔ ∃ f : ℝ, S = f • eta := by
  constructor
  · intro h
    exact ⟨_, multiple_of_metric S hS h⟩
  · rintro ⟨f, rfl⟩ k hk
    exact vanishes_on_light_rays f k hk

/-! ## Einstein's equation, up to one number -/

/-- **From light rays to Einstein's equation.** Let `R` stand for the curvature at a point and
`T` for the energy and momentum there. Suppose `R(k, k) = κ T(k, k)` for every light ray `k`.
Then `R - κ T` is a multiple of the metric. -/
theorem einstein_up_to_metric (R T : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm) (hT : T.IsSymm)
    (κ : ℝ) (h : ∀ k, IsLightRay k → quad R k = κ * quad T k) :
    ∃ f : ℝ, R - κ • T = f • eta := by
  refine (vanishes_on_light_rays_iff _ (hR.sub (hT.smul κ))).mp fun k hk => ?_
  have hk' := h k hk
  unfold quad at hk' ⊢
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hk', smul_eq_mul,
    sub_self]

/-- The converse. If `R - κ T` is a multiple of the metric, then `R(k, k) = κ T(k, k)` on
every light ray. So the light rays see everything in Einstein's equation except the multiple. -/
theorem light_ray_relation (R T : Matrix (Fin 4) (Fin 4) ℝ) (κ f : ℝ)
    (h : R - κ • T = f • eta) (k : Fin 4 → ℝ) (hk : IsLightRay k) :
    quad R k = κ * quad T k := by
  have hR : R = f • eta + κ • T := by rw [← h, sub_add_cancel]
  have h0 := vanishes_on_light_rays f k hk
  unfold quad at h0 ⊢
  rw [hR, Matrix.add_mulVec, dotProduct_add, h0, zero_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- The two statements are the same. -/
theorem light_ray_relation_iff (R T : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm)
    (hT : T.IsSymm) (κ : ℝ) :
    (∀ k, IsLightRay k → quad R k = κ * quad T k) ↔ ∃ f : ℝ, R - κ • T = f • eta := by
  constructor
  · exact einstein_up_to_metric R T hR hT κ
  · rintro ⟨f, hf⟩ k hk
    exact light_ray_relation R T κ f hf k hk

/-- The trace of a form, taken with the metric. -/
def tr (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := -(S 0 0) + S 1 1 + S 2 2 + S 3 3

/-- The multiple is a quarter of the difference of the traces. -/
theorem multiple_is_a_quarter_of_the_trace (R T : Matrix (Fin 4) (Fin 4) ℝ) (κ f : ℝ)
    (h : R - κ • T = f • eta) : f = (tr R - κ * tr T) / 4 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h22 := congrFun (congrFun h 2) 2
  have h33 := congrFun (congrFun h 3) 3
  simp [eta] at h00 h11 h22 h33
  unfold tr
  linarith

/-! ## Where the constant comes from -/

/-- **Heat for each unit of area.** A horizon seen by an observer with acceleration `a` has
the temperature `ħ a / (2 π c k_B)`. Each unit of its area hides the entropy
`k_B / (4 ℓ_P²)`, with `ℓ_P² = G ħ / c³`. Their product is the heat that crosses the horizon
for each unit of area gained. It is `a c² / (8 π G)`. Planck's constant and Boltzmann's
constant have cancelled. -/
theorem heat_per_area (G hbar c kB a : ℝ) (hG : 0 < G) (hh : 0 < hbar) (hc : 0 < c)
    (hk : 0 < kB) :
    hbar * a / (2 * Real.pi * c * kB) * (kB / (4 * (G * hbar / c ^ 3)))
      = a * c ^ 2 / (8 * Real.pi * G) := by
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The two temperatures agree, as algebra. Put the number `c⁴ / (4 G M)` in the place of the
acceleration in Unruh's formula `ħ a / (2 π c k_B)`, and the result is Hawking's temperature of
a black hole of mass `M`. That number is not the acceleration of anything at the horizon. It is
the surface gravity `κ`: the acceleration of an observer who hovers at a fixed radius just
outside the horizon, multiplied by the redshift factor to a distant observer, in the limit at
the horizon (`surface_gravity_is_redshifted_hover`). The hovering observer's own acceleration
grows without bound there (`hoverAcceleration_tendsto_atTop`). This theorem does not show why
`κ` belongs in Unruh's formula. -/
theorem black_hole_temperature_is_horizon_temperature (G hbar c kB M : ℝ) (hG : 0 < G)
    (hc : 0 < c) (hk : 0 < kB) (hM : 0 < M) :
    hbar * c ^ 3 / (8 * Real.pi * G * M * kB)
      = hbar * (c ^ 4 / (4 * G * M)) / (2 * Real.pi * c * kB) := by
  have hπ := Real.pi_pos
  field_simp
  ring

/-! ## An accelerating observer has a horizon -/

/-- Where an observer with steady acceleration `a` is, when their own clock shows `τ`. The
frame is the one in which the observer is at rest at `τ = 0`. -/
noncomputable def obsX (c a τ : ℝ) : ℝ := c ^ 2 / a * Real.cosh (a * τ / c)

/-- The time in that frame at which the observer is there. -/
noncomputable def obsT (c a τ : ℝ) : ℝ := c / a * Real.sinh (a * τ / c)

/-- The path of the observer is a hyperbola: `x² - (c t)² = (c² / a)²`. -/
theorem observer_path (c a τ : ℝ) :
    obsX c a τ ^ 2 - (c * obsT c a τ) ^ 2 = (c ^ 2 / a) ^ 2 := by
  unfold obsX obsT
  linear_combination (c ^ 2 / a) ^ 2 * Real.cosh_sq (a * τ / c)

/-- The observer stays ahead of the light ray `x = c t` for ever. -/
theorem observer_ahead_of_light (c a τ : ℝ) (hc : 0 < c) (ha : 0 < a) :
    c * obsT c a τ < obsX c a τ := by
  unfold obsX obsT
  have h : Real.sinh (a * τ / c) < Real.cosh (a * τ / c) := Real.sinh_lt_cosh _
  have hk : 0 < c ^ 2 / a := by positivity
  calc c * (c / a * Real.sinh (a * τ / c)) = c ^ 2 / a * Real.sinh (a * τ / c) := by ring
    _ < c ^ 2 / a * Real.cosh (a * τ / c) := mul_lt_mul_of_pos_left h hk

/-- **An accelerating observer has a horizon.** Take any event on or behind the light ray
`x = c t`. No signal that travels at the speed of light or slower gets from that event to
the observer, however long the observer waits. -/
theorem accelerating_observer_has_a_horizon (c a t₀ x₀ τ : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hbehind : x₀ ≤ c * t₀) :
    ¬ (|obsX c a τ - x₀| ≤ c * (obsT c a τ - t₀)) := by
  intro h
  have h1 := observer_ahead_of_light c a τ hc ha
  have h2 : obsX c a τ - x₀ ≤ c * (obsT c a τ - t₀) := (le_abs_self _).trans h
  linarith

/-! ## The surface gravity of a black hole -/

/-- The acceleration that a rocket needs to hover at the radius `r` outside a black hole whose
horizon has the radius `rs`, measured by the rocket's own accelerometer. This is the standard
formula `c² f' / (2 √f)` of general relativity for the static observer in the Schwarzschild
geometry, with `f = 1 - rs / r`. It is an input here: this file does not derive it from the
metric. -/
noncomputable def hoverAcceleration (c rs r : ℝ) : ℝ :=
  c ^ 2 * rs / (2 * r ^ 2 * Real.sqrt (1 - rs / r))

/-- The redshift factor `√(1 - rs / r)`: the rate of a clock hovering at the radius `r`,
compared with a clock far away. -/
noncomputable def redshift (rs r : ℝ) : ℝ := Real.sqrt (1 - rs / r)

/-- Seen from far away, the hovering acceleration is scaled down by the redshift factor, and
what remains is `c² rs / (2 r²)`, which is `G M / r²` when `rs = 2 G M / c²`. -/
theorem hover_times_redshift (c rs r : ℝ) (hr : 0 < r) (hrs : rs < r) :
    hoverAcceleration c rs r * redshift rs r = c ^ 2 * rs / (2 * r ^ 2) := by
  unfold hoverAcceleration redshift
  have h1 : 0 < 1 - rs / r := by
    rw [sub_pos, div_lt_one hr]
    exact hrs
  have h2 : Real.sqrt (1 - rs / r) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  generalize Real.sqrt (1 - rs / r) = s at h2 ⊢
  field_simp

/-- The value `c² rs / (2 r²)` tends to `c² / (2 rs)` as `r` comes down to `rs`. -/
theorem redshifted_limit (c rs : ℝ) (hrs : 0 < rs) :
    Filter.Tendsto (fun r : ℝ => c ^ 2 * rs / (2 * r ^ 2))
      (nhdsWithin rs (Set.Ioi rs)) (nhds (c ^ 2 / (2 * rs))) := by
  have hca : ContinuousAt (fun r : ℝ => c ^ 2 * rs / (2 * r ^ 2)) rs :=
    ContinuousAt.div₀ (f := fun _ => c ^ 2 * rs) (g := fun r => 2 * r ^ 2) continuousAt_const (by fun_prop) (by positivity)
  have hv : c ^ 2 * rs / (2 * rs ^ 2) = c ^ 2 / (2 * rs) := by
    field_simp
  rw [← hv]
  exact hca.tendsto.mono_left nhdsWithin_le_nhds

/-- **The surface gravity.** As the hovering radius comes down to the horizon, the hovering
acceleration times the redshift factor tends to `c² / (2 rs)`. -/
theorem hover_times_redshift_tendsto (c rs : ℝ) (hrs : 0 < rs) :
    Filter.Tendsto (fun r => hoverAcceleration c rs r * redshift rs r)
      (nhdsWithin rs (Set.Ioi rs)) (nhds (c ^ 2 / (2 * rs))) := by
  refine (redshifted_limit c rs hrs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hover_times_redshift c rs r (hrs.trans hr) hr).symm

/-- **The surface gravity of a black hole of mass `M` is `c⁴ / (4 G M)`.** Its horizon has the
radius `2 G M / c²`. The hovering acceleration, scaled down by the redshift to a distant
observer, tends to `c⁴ / (4 G M)` at the horizon. This is the number that
`black_hole_temperature_is_horizon_temperature` puts in Unruh's formula, and the value of
`Unruh.surfaceGravity_schwarzschild`. -/
theorem surface_gravity_is_redshifted_hover (G c M : ℝ) (hG : 0 < G) (hc : 0 < c)
    (hM : 0 < M) :
    Filter.Tendsto (fun r => hoverAcceleration c (2 * G * M / c ^ 2) r
        * redshift (2 * G * M / c ^ 2) r)
      (nhdsWithin (2 * G * M / c ^ 2) (Set.Ioi (2 * G * M / c ^ 2)))
      (nhds (c ^ 4 / (4 * G * M))) := by
  have h := hover_times_redshift_tendsto c (2 * G * M / c ^ 2) (by positivity)
  have hv : c ^ 2 / (2 * (2 * G * M / c ^ 2)) = c ^ 4 / (4 * G * M) := by
    field_simp
    ring
  rwa [hv] at h

/-- **The hovering observer's own acceleration has no limit.** As the radius comes down to
the horizon, the acceleration the rocket needs grows without bound. So the surface gravity is
not the acceleration of anything at the horizon; it is a limit of redshifted accelerations. -/
theorem hoverAcceleration_tendsto_atTop (c rs : ℝ) (hc : c ≠ 0) (hrs : 0 < rs) :
    Filter.Tendsto (hoverAcceleration c rs) (nhdsWithin rs (Set.Ioi rs)) Filter.atTop := by
  have hfun : hoverAcceleration c rs =
      fun r => c ^ 2 * rs / (2 * r ^ 2) * (redshift rs r)⁻¹ := by
    funext r
    unfold hoverAcceleration redshift
    rw [div_mul_eq_div_div, div_eq_mul_inv (c ^ 2 * rs / (2 * r ^ 2))]
  have hcont : ContinuousAt (redshift rs) rs := by
    unfold redshift
    exact Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id hrs.ne'))
  have h0 : redshift rs rs = 0 := by
    simp [redshift, hrs.ne']
  have hred : Filter.Tendsto (redshift rs) (nhdsWithin rs (Set.Ioi rs))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← h0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : rs < r := hr
      have h1 : 0 < 1 - rs / r := by
        rw [sub_pos, div_lt_one (hrs.trans hr')]
        exact hr'
      exact Real.sqrt_pos.mpr h1
  rw [hfun]
  have hC : 0 < c ^ 2 / (2 * rs) := by positivity
  exact (redshifted_limit c rs hrs).pos_mul_atTop hC (tendsto_inv_nhdsGT_zero.comp hred)

end Theory.Horizon
