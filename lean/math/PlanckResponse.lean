import math.MassiveResponse

/-!
# A quantitative test at collider energies

Use a quadratic correction to the kinetic operator. Mixing need not be
diagonal, normal or finite dimensional. Given a Planck-scale norm bound
on that operator, derive the coefficients by iteration and bound the
entire remainder relative to the leading response, including zero modes.
This does not determine the cutoff of a quantum theory of gravity.
-/
namespace Theory.PlanckResponse
open Scales Filter Topology MassiveResponse
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Term (K : V →L[ℝ] V) (E : ℝ) (x : V) (n : ℕ) := (fun v => E^2 • K v)^[n] x

variable (K : V →L[ℝ] V) {E P : ℝ} {x y : V}

theorem iterate (h : y = x + E^2 • K y) (n : ℕ) :
    y - ∑ i ∈ Finset.range n, Term K E x i = Term K E y n := by
  induction n with
  | zero => simp [Term]
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range (n+1), Term K E x i) =
        E^2 • K (∑ i ∈ Finset.range n, Term K E x i) + x := by
      rw [Finset.sum_range_succ',map_sum,Finset.smul_sum]
      simp [Term,Function.iterate_succ_apply']
    rw [hs]
    conv_lhs => lhs; rw [h]
    rw [add_comm x,add_sub_add_right_eq_sub,← smul_sub,← map_sub,ih]
    exact (Function.iterate_succ_apply' (fun v => E^2 • K v) n y).symm

theorem remainder (h : y = x + E^2 • K y) (hp : 0 < P) (hk : ‖K‖ ≤ 1 / P)
    (hE : E^2 < P) (n : ℕ) :
    ‖y - ∑ i ∈ Finset.range n, Term K E x i‖ ≤
      (E^2 / P)^n * (‖x‖ / (1 - E^2 / P)) := by
  have hq : 0 ≤ E^2 / P := by positivity
  have hlt := sub_pos.mpr ((div_lt_one hp).mpr hE)
  have bound (z : V) : ‖E^2 • K z‖ ≤ E^2 / P * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg E)]
    calc
      _ ≤ E^2 * ((1 / P) * ‖z‖) := mul_le_mul_of_nonneg_left
        ((K.le_opNorm z).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg z))) (sq_nonneg E)
      _ = _ := by ring
  rw [iterate K h]
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    change ‖y‖ ≤ _
    apply (le_div_iff₀ hlt).mpr
    have hh := norm_add_le x (E^2 • K y)
    rw [← h] at hh
    linarith [bound y]
  | succ n ih =>
    have hs : Term K E y (n+1) = E^2 • K (Term K E y n) := Function.iterate_succ_apply' _ _ _
    rw [hs,pow_succ' (E^2/P) n,mul_assoc]
    exact (bound _).trans (mul_le_mul_of_nonneg_left ih hq)

theorem series (h : y = x + E^2 • K y) (hp : 0 < P) (hk : ‖K‖ ≤ 1 / P) (hE : E^2 < P) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, Term K E x i) atTop (𝓝 y) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ E^2 / P by positivity) ((div_lt_one hp).mpr hE)).mul_const
      (‖x‖ / (1 - E^2 / P))
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [norm_sub_rev]
    exact remainder K h hp hk hE n) ht

/-- A dimensionless estimate for any scale and any tolerance.
The bound includes all orders in the converging series. -/
theorem relative_error (h : y = x + E^2 • K y) (hp : 0 < P) (hk : ‖K‖ ≤ 1 / P)
    (he : E^2 < P) {δ : ℝ} (err : E^2 / P ≤ δ * (1 - E^2 / P)) :
    ‖y - x‖ ≤ δ * ‖x‖ := by
  have ht := (div_lt_one hp).mpr he
  have hh := remainder K h hp hk he 1
  simp only [Finset.sum_range_one,Term,Function.iterate_zero_apply,pow_one] at hh
  apply hh.trans
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr ht)]
  exact (mul_le_mul_of_nonneg_right err (norm_nonneg x)).trans_eq (by ring)

theorem gravity_error (K : Tensor →L[ℝ] Tensor) (k : Vec) (H Y : Tensor)
    (h : Y = gravity (E • k) H + E^2 • K Y)
    (hp : 0 < P) (hk : ‖K‖ ≤ 1 / P) (he : E^2 < P)
    {δ : ℝ} (err : E^2 / P ≤ δ * (1 - E^2 / P)) :
    ‖Y - E^2 • gravity k H‖ ≤ δ * ‖E^2 • gravity k H‖ := by
  rw [gravity_scale] at h
  exact relative_error K h hp hk he err

end
end Theory.PlanckResponse
