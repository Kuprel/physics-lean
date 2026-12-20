import math.FluxPhase

/-!
# A unit-flux circular hole at a prescribed charge

The inputs are the flux rank N and angular momentum k.
The small hole has area π/N. Its net moment over the disk
is π k/N². The phase convention places the hole on the
negative real axis for a signed comparison.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open Filter Topology Multipole

def position (N k : ℕ) := anchor ((k:ℝ)/N)

def giant (N k : ℕ) := hole (cell N) (position N k)

def normalized (N k q : ℕ) (Y : ℝ) :=
  detected (giant N k) (cell N) q Y / (Real.sqrt q:ℂ)

def quotient (f : ℂ → ℝ) (N q : ℕ) (Y Z : ℝ) :=
  ‖detected f (cell N) q Y‖ / ‖detected f (cell N) q Z‖

variable {K : ℕ → ℕ} {a Y Z : ℝ} {q : ℕ}

theorem anchor_inside (ha : a ∈ Set.Ioc (0:ℝ) 1) : ‖anchor a‖ < 1 := by
  nlinarith [anchor_norm ha.2,ha.1]

theorem anchor_ne (ha : a < 1) : anchor a ≠ 0 := by
  have e := anchor_norm ha.le
  intro h
  rw [h,norm_zero] at e
  linarith

theorem moving_anchor (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun N => position N (K N)) atTop (𝓝 (anchor a)) :=
  (show Continuous anchor by unfold anchor; fun_prop).continuousAt.tendsto.comp e

theorem admissible (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ N in atTop, Circular (cell N) ((K N:ℝ)/N) (giant N (K N)) := by
  filter_upwards [h,nested (anchor_inside ha) (moving_anchor e),eventually_gt_atTop 0]
    with N hN t n
  have d : (K N:ℝ)/N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hN)
  exact (circular_iff (cell_pos n)).mpr
    ⟨position N (K N),rfl,by rw [position,anchor_norm d]; ring,t⟩

theorem anchor_limit (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => normalized N (K N) q Y) atTop
      (𝓝 (-window q Y (anchor a) / (Real.sqrt q:ℂ))) :=
  (response_at_rank (anchor_inside ha) (moving_anchor e) u hy).div_const _

theorem magnitude_limit {D : ℕ → ℂ → ℝ}
    (c : ∀ᶠ N in atTop, Circular (cell N) ((K N:ℝ)/N) (D N))
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => ‖detected (D N) (cell N) q Y‖) atTop (𝓝 ‖-window q Y (anchor a)‖) := by
  apply (response_at_rank (anchor_inside ha) (moving_anchor e) u hy).norm.congr'
  filter_upwards [c,eventually_gt_atTop 0] with N t hN
  exact (fixed_magnitude t (cell_pos hN) q hy).symm

theorem quotient_limit {D : ℕ → ℂ → ℝ}
    (c : ∀ᶠ N in atTop, Circular (cell N) ((K N:ℝ)/N) (D N))
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) (hz : 0 < Z) :
    Tendsto (fun N => quotient (D N) N q Y Z) atTop
      (𝓝 ((Y^2/(1-a+Y^2) / (Z^2/(1-a+Z^2)))^(q+2))) := by
  have v : a ∈ Set.Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have t := (magnitude_limit c e v u hy).div (magnitude_limit c e v u hz)
    (amplitude_ne q (anchor_ne ha.2) hz)
  rw [amplitude_norm _ _ hy,amplitude_norm _ _ hz,mul_div_mul_right _ _
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (anchor_ne ha.2))),damping,damping,
    anchor_norm ha.2.le,← div_pow] at t
  exact t

end
end Theory.Droplet.Flux
