import math.FluxModuli
import math.PlaneGaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Regular radial Kähler potentials for the translation coordinate

Use a holomorphic polarization and require the curvature of the
Hermitian line to be the reduced symplectic form in quantum units.
For a radial potential K(u), u=|p|², the scalar curvature equation
is (u K')'=ω(1,i)/(2η). Regularity at zero removes the logarithmic
solution. An additive constant scales every inner product equally.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Real Set

def radialSlope (K : ℝ → ℝ) (u : ℝ) := u * deriv K u

def potential (N : ℕ) (u : ℝ) := units N * u

def metric (N : ℕ) (K : ℝ → ℝ) (z : ℂ) := exp (-K (‖position N z‖^2))

def spanSq (N : ℕ) := cap (cell N) ^ 2

structure Regular (N : ℕ) (K : ℝ → ℝ) : Prop where
  continuous : ContinuousOn K (Ico 0 (spanSq N))
  smooth : DifferentiableOn ℝ K (Ioo 0 (spanSq N))
  finite : ContinuousOn (radialSlope K) (Ico 0 (spanSq N))
  curvature : ∀ u ∈ Ioo (0:ℝ) (spanSq N), HasDerivAt (radialSlope K) (units N) u

variable {N : ℕ} {K : ℝ → ℝ} {u : ℝ}

theorem slope_linear (N : ℕ) : radialSlope (potential N) = potential N := by
  funext x
  unfold radialSlope potential
  rw [((hasDerivAt_id' x).const_mul (units N)).deriv,mul_one,mul_comm]

theorem regular (N : ℕ) : Regular N (potential N) := by
  have e (x : ℝ) : HasDerivAt (potential N) (units N) x := by
    simpa [potential] using! (hasDerivAt_id' x).const_mul (units N)
  have h : Continuous (potential N) := continuous_const.mul continuous_id
  exact ⟨h.continuousOn,fun x _ => (e x).differentiableAt.differentiableWithinAt,
    (slope_linear N).symm ▸ h.continuousOn,fun x _ => (slope_linear N).symm ▸ e x⟩

theorem Regular.derivative (h : Regular N K) (p : u ∈ Ioo (0:ℝ) (spanSq N)) :
    deriv K u = units N := by
  obtain ⟨_,_,w⟩ := exists_hasDerivAt_eq_slope (radialSlope K) (fun _ => units N) p.1
    (h.finite.mono fun _ hx => ⟨hx.1,hx.2.trans_lt p.2⟩)
    (fun x hx => h.curvature x ⟨hx.1,hx.2.trans p.2⟩)
  rw [radialSlope,radialSlope,zero_mul,sub_zero,sub_zero,mul_div_cancel_left₀ _ p.1.ne'] at w
  exact w.symm

theorem Regular.unique (h : Regular N K) (p : u ∈ Ico (0:ℝ) (spanSq N)) :
    K u = K 0 + potential N u := by
  rcases p.1.eq_or_lt with rfl|hp
  · simp [potential]
  have b : Ioo 0 u ⊆ Ioo 0 (spanSq N) := fun _ hx => ⟨hx.1,hx.2.trans p.2⟩
  obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope K hp
    (h.continuous.mono fun _ hv => ⟨hv.1,hv.2.trans_lt p.2⟩) (h.smooth.mono b)
  rw [h.derivative (b hx),sub_zero,eq_div_iff hp.ne'] at e
  unfold potential
  linarith

theorem physical_radius (hn : 0 < N) {z : ℂ} (hz : z ∈ domain N) :
    ‖position N z‖^2 ∈ Ico (0:ℝ) (spanSq N) := by
  have c := cell_pos hn
  exact ⟨sq_nonneg _,(sq_lt_sq₀ (norm_nonneg _) (cap_pos c).le).mpr
    ((inside_iff c _).mp ((valid_iff hn z).mp hz))⟩

theorem metric_eq (hn : 0 < N) (z : ℂ) :
    metric N (potential N) z = PlaneGaussian.gaussian z := by
  rw [metric,potential,position_norm hn,div_pow,sq_sqrt (units_pos hn).le,
    mul_div_cancel₀ _ (units_pos hn).ne',PlaneGaussian.gaussian]

theorem Regular.weight (h : Regular N K) (hn : 0 < N) {z : ℂ} (hz : z ∈ domain N) :
    metric N K z = exp (-K 0) * PlaneGaussian.gaussian z := by
  rw [← metric_eq hn,metric,metric,h.unique (physical_radius hn hz),neg_add,exp_add]

end
end Theory.Droplet.Flux.Position
