import math.FluxTranslations
import math.FluxCharacterization

/-!
# The position disk of one flux quantum

Strict containment gives the exact open disk of displacements.
Rescale by the symplectic area per quantum, with a minus sign to
fix the phase of the angular momentum eigenstates. In this chart
the classical charge is the maximum minus the squared radius.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Real Metric Filter Topology

def cap (s : ℝ) := outer s * (outer s - √s)

def units (N : ℕ) := translationForm N (cell N) 1 Complex.I / (2*Edge.planck N)

def position (N : ℕ) (z : ℂ) := -(√(units N))⁻¹ • z

def cutoff (N : ℕ) := √(units N) * cap (cell N)

def domain (N : ℕ) := ball (0:ℂ) (cutoff N)

def geometry (N : ℕ) (z : ℂ) := hole (cell N) (position N z)

def momentum (N : ℕ) (z : ℂ) := N * charge (cell N) (geometry N z)

variable {s : ℝ} {N : ℕ}

theorem separation (h : 0 < s) (p : ℂ) :
    dist (spot s p) (shift s p) = ‖p‖ / outer s := by
  have a := outer_pos h.le
  have b : outer s - s / outer s = (outer s)⁻¹ := by
    field_simp
    linarith [outer_sq h.le]
  rw [dist_eq_norm,spot,shift,← sub_smul,b,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),div_eq_mul_inv,mul_comm]

theorem inside_iff (h : 0 < s) (p : ℂ) :
    dist (spot s p) (shift s p) + √s < outer s ↔ ‖p‖ < cap s := by
  rw [separation h,← lt_sub_iff_add_lt,div_lt_iff₀ (outer_pos h.le),cap,mul_comm]

theorem cap_pos (h : 0 < s) : 0 < cap s :=
  mul_pos (outer_pos h.le) (sub_pos.mpr (sqrt_lt_sqrt h.le (by linarith : s < 1+s)))

theorem cap_lt (h : 0 < s) : cap s < 1 := by
  have g : √s < outer s := sqrt_lt_sqrt h.le (by linarith : s < 1+s)
  have t := mul_lt_mul_of_pos_right g (sqrt_pos.mpr h)
  rw [mul_self_sqrt h.le] at t
  rw [cap,mul_sub,← sq,outer_sq h.le]
  linarith

theorem cap_limit : Tendsto (fun N => cap (cell N)) atTop (𝓝 1) := by
  have c : Continuous cap := by unfold cap outer; fun_prop
  simpa [cap,outer] using! (c.tendsto 0).comp cell_zero

theorem units_eq (hn : 0 < N) : units N = N := by
  rw [units,one_cell hn,Edge.planck]
  simp
  field_simp

theorem units_pos (hn : 0 < N) : 0 < units N := by rw [units_eq hn]; positivity

theorem cutoff_pos (hn : 0 < N) : 0 < cutoff N :=
  mul_pos (sqrt_pos.mpr (units_pos hn)) (cap_pos (cell_pos hn))

theorem cutoff_sq (hn : 0 < N) : cutoff N ^ 2 = N * cap (cell N) ^ 2 := by
  rw [cutoff,mul_pow,sq_sqrt (units_pos hn).le,units_eq hn]

theorem position_norm (hn : 0 < N) (z : ℂ) : ‖position N z‖ = ‖z‖/√(units N) := by
  have h := units_pos hn
  rw [position,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity),div_eq_mul_inv,mul_comm]

theorem valid_iff (hn : 0 < N) (z : ℂ) :
    z ∈ domain N ↔ dist (spot (cell N) (position N z)) (shift (cell N) (position N z)) +
      √(cell N) < outer (cell N) := by
  rw [domain,mem_ball,dist_zero_right,cutoff,inside_iff (cell_pos hn),
    position_norm hn,div_lt_iff₀ (sqrt_pos.mpr (units_pos hn)),mul_comm]

theorem charge_eq (hn : 0 < N) (z : ℂ) : momentum N z = N-‖z‖^2 := by
  rw [momentum,geometry,hole_charge (cell_pos hn),position_norm hn,
    div_pow,sq_sqrt (units_pos hn).le,units_eq hn,mul_sub,mul_one,
    mul_div_cancel₀ _ (by positivity)]

theorem valid (hn : 0 < N) {z : ℂ} (hz : z ∈ domain N) :
    Circular (cell N) (momentum N z / N) (geometry N z) := by
  rw [momentum,mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0),geometry,
    hole_charge (cell_pos hn)]
  exact (circular_iff (cell_pos hn)).mpr ⟨_,rfl,rfl,(valid_iff hn z).mp hz⟩

theorem range (hn : 0 < N) {z : ℂ} (hz : z ∈ domain N) :
    0 < momentum N z ∧ momentum N z ≤ N := by
  have t := (inside_iff (cell_pos hn) _).mp ((valid_iff hn _).mp hz)
  have d := t.trans (cap_lt (cell_pos hn))
  rw [momentum,geometry,hole_charge (cell_pos hn)]
  exact ⟨mul_pos (by positivity) (by nlinarith [norm_nonneg (position N z)]),
    mul_le_of_le_one_right (by positivity) (by simp)⟩

end
end Theory.Droplet.Flux.Position
