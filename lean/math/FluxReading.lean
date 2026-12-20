import math.FluxPuncture
import math.DropletWindow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The classical scalar response of a centered hole

Only the bulk scalar is differentiated. The measure on the plane
enters through the positive-height solution of the droplet equations.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Multipole Filter Topology

def response (p : ℂ) (q : ℕ) (Y s : ℝ) :=
  (Real.pi*s)⁻¹ • Multipole.reading (Droplet.surface (fun z => (hole s p z:ℂ))) q Y

variable {q : ℕ} {Y : ℝ}

theorem window_smooth (q : ℕ) (hy : 0 < Y) : ContDiff ℝ 1 (window q Y) := by
  have a : ContDiff ℝ 1 (fun z : ℂ => ‖z‖^2) := contDiff_id.norm_sq ℂ
  have b : ContDiff ℝ 1 (damping q Y) := by
    have n : ∀ z : ℂ, ‖z‖^2+Y^2 ≠ 0 := fun _ => by positivity
    exact (contDiff_const.div (a.add contDiff_const) n).pow _
  exact (Complex.ofRealCLM.contDiff.comp b).mul (contDiff_id.pow _)

theorem window_angular (q : ℕ) (Y : ℝ) : Angular (window q Y) q := by
  intro u z
  simp only [window,damping,norm_mul,Circle.norm_coe,one_mul,mul_pow]
  ring

theorem response_eq (p : ℂ) (q : ℕ) (hy : 0 < Y) (s : ℝ) :
    response p q Y s = unitMoment (window q Y) p s := by
  have t : Integrable (fun z => (hole s p z:ℂ)) :=
    Complex.ofRealCLM.integrable_comp (hole_integrable _ _)
  rw [response,axis_formula t _ hy,unitMoment]
  apply congrArg ((Real.pi*s)⁻¹ • ·)
  apply integral_congr_ae
  filter_upwards with z
  rw [window,Complex.real_smul]
  ring

theorem response_limit (p : ℂ) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (response p q Y) (𝓝[>] 0) (𝓝 (-window q Y p)) :=
  ((window_angular q Y).puncture u (window_smooth q hy) p).congr'
    (.of_forall fun s => (response_eq p q hy s).symm)

theorem amplitude_norm (q : ℕ) (p : ℂ) (hy : 0 < Y) :
    ‖-window q Y p‖ = damping q Y p * ‖p‖^q := by
  rw [norm_neg,window,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (damping_bounds q hy p).1]

theorem amplitude_ne (q : ℕ) {p : ℂ} (hp : p ≠ 0) (hy : 0 < Y) :
    ‖-window q Y p‖ ≠ 0 := by
  rw [amplitude_norm _ _ hy]
  have t := norm_pos_iff.mpr hp
  unfold damping
  positivity

end
end Theory.Droplet.Flux
