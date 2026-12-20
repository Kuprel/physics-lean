import math.DropletEdgeStandard
import math.DropletEdgeCharge
import math.FluxOrbit

/-!
# Absolute comparison with the circular vacuum

The classical measurement is the positive-height scalar derivative
divided by π and by the norm of an excitation of the empty circle.
The matrix measurement uses the norms of the trace and the two
centered minors. Neither definition uses the other measurement.
-/
namespace Theory.Giant.Comparison
noncomputable section
set_option autoImplicit false
open Droplet Filter Topology Sea

variable {N q : ℕ} {a Y : ℝ} {K : ℕ → ℕ}

theorem conversion (hn : 0 < N) (hq : 0 < q) (Y : ℝ) (f : ℂ → ℝ) :
    Edge.calibrated N q Y f = Flux.detected f (Flux.cell N) q Y / (Real.sqrt q:ℂ) := by
  rw [Edge.calibrated,Edge.signal,Edge.standard_eq hn hq,Flux.detected,Flux.cell,Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem oriented (hn : 0 < N) (hq : 0 < q) (k : ℕ) (Y : ℝ) :
    Edge.calibrated N q Y (Flux.giant N k) = Flux.normalized N k q Y :=
  conversion hn hq Y _

theorem absolute_match (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => matrixScan N (K N) q Y -
      Edge.calibrated N q Y (Flux.giant N (K N))) atTop (𝓝 0) := by
  apply (signed_match h e ha u hy).congr'
  filter_upwards [eventually_gt_atTop 0] with N n
  rw [oriented n (by omega)]

theorem arbitrary_phase {D : ℕ → ℂ → ℝ}
    (h : ∀ᶠ N in atTop, K N ≤ N) (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y)
    (c : ∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((K N:ℝ)/N) (D N)) :
    Tendsto (fun N => ‖matrixScan N (K N) q Y‖ - ‖Edge.calibrated N q Y (D N)‖)
      atTop (𝓝 0) := by
  have hm := (matrix_limit h e ha u hy).norm.sub (classical_limit e ha u hy).norm
  rw [sub_self] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop 0,c] with N n d
  rw [conversion n (by omega),Flux.normalized,norm_div,norm_div,
    Flux.fixed_magnitude d (Flux.cell_pos n) _ hy]
  rfl

theorem same_units (ha : a ∈ Set.Ioo (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    (∀ᶠ N in atTop, (∃ θ, Orbit N (chargeAt a N) θ) ∧
      Flux.Circular (Flux.cell N) ((chargeAt a N:ℝ)/N) (Flux.giant N (chargeAt a N))) ∧
    heightProfile q a Y ≠ 0 ∧
    Tendsto (fun N => matrixScan N (chargeAt a N) q Y) atTop (𝓝 (heightProfile q a Y)) ∧
    Tendsto (fun N => Edge.calibrated N q Y (Flux.giant N (chargeAt a N))) atTop
      (𝓝 (heightProfile q a Y)) ∧
    ∀ D : ℕ → ℂ → ℝ, (∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((chargeAt a N:ℝ)/N) (D N)) →
      Tendsto (fun N => ‖matrixScan N (chargeAt a N) q Y‖ - ‖Edge.calibrated N q Y (D N)‖)
        atTop (𝓝 0) := by
  have b : a ∈ Set.Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have h : ∀ᶠ N in atTop, chargeAt a N ≤ N := .of_forall (charge_bound b.2)
  have e := charge_limit b.1.le
  refine ⟨realized b,?_,matrix_limit h e b u hy,?_,fun _ => arbitrary_phase h e b u hy⟩
  · apply norm_ne_zero_iff.mp
    rw [profile_norm _ b.2 hy]
    exact mul_ne_zero (pow_ne_zero _ (fraction_pos b.2 hy).ne')
      (norm_ne_zero_iff.mpr (coefficient_ne u ha.2))
  apply (classical_limit e b u hy).congr'
  filter_upwards [eventually_gt_atTop 0] with N n
  rw [oriented n (by omega)]

def intensity (q : ℕ) (a Y : ℝ) :=
  ((1-a)^q / q) * (Y^2 / (1-a+Y^2))^(2*(q+2))

theorem power_value (b : a ≤ 1) (q : ℕ) (hy : 0 < Y) :
    ‖heightProfile q a Y‖^2 = intensity q a Y := by
  rw [profile_norm q b hy,coefficientAt,norm_mul,norm_neg,norm_pow,norm_neg,norm_one,
    one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (div_nonneg (pow_nonneg (sub_nonneg.mpr b) _) (Nat.cast_nonneg _)),
    intensity,Sea.fraction,← pow_mul,Nat.mul_comm,mul_comm]

theorem intensity_limits (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => ‖matrixScan N (chargeAt a N) q Y‖^2) atTop (𝓝 (intensity q a Y)) ∧
    ∀ D : ℕ → ℂ → ℝ, (∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((chargeAt a N:ℝ)/N) (D N)) →
      Tendsto (fun N => ‖Edge.calibrated N q Y (D N)‖^2) atTop (𝓝 (intensity q a Y)) := by
  have h : ∀ᶠ N in atTop, chargeAt a N ≤ N := .of_forall (charge_bound ha.2)
  have e := charge_limit ha.1.le
  have m := (matrix_limit h e ha u hy).norm
  rw [← power_value ha.2 q hy]
  refine ⟨m.pow _,fun D b => ?_⟩
  have t := m.sub (arbitrary_phase h e ha u hy b)
  simp only [sub_sub_cancel,sub_zero] at t
  exact t.pow _

end
end Theory.Giant.Comparison
