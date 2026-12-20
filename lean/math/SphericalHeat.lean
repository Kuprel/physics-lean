import math.SphericalEscape
import math.HorizonCutoff

/-!
# Schwarzschild entropy from escape, a smooth thermal circle and heat

The period used by the thermometer is selected by regularity at the
causal threshold. We integrate d(M c²)/T with the zero of entropy at
zero mass. Only positive masses enter the integral. The area is computed
separately by integrating the angular metric.
-/
namespace Theory.Spherical
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Set Schwarzschild HorizonCutoff Unruh

def lengthMass (G c M : ℝ) := G * M / c^2

def threshold (G c M : ℝ) := 2*G*M/c^2

def period (G c M : ℝ) := 2*π*c/surfaceGravity c (threshold G c M)

def heat (c h k M : ℝ) (P : ℝ → ℝ) :=
  ∫ x in Ioc (0:ℝ) M, deriv (fun a => a*c^2) x / kmsTemperature h k (P x)

def thermal (G h c k M : ℝ) := heat c h k M (period G c)

variable {G M c h k r P : ℝ}

theorem escape (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) :
    Escapes (lengthMass G c M) r ↔ threshold G c M < r := by
  rw [escape_iff (by unfold lengthMass; positivity)]
  unfold threshold lengthMass
  ring_nf

/-- The radius in both lapse conventions agrees at every point. -/
theorem lapse_eq (G c M r : ℝ) :
    Schwarzschild.lapse (lengthMass G c M) r⁻¹ = Unruh.lapse (threshold G c M) r := by
  unfold Schwarzschild.lapse lengthMass threshold Unruh.lapse
  ring

theorem unique_threshold (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) :
    (∀ y : ℝ, Escapes (lengthMass G c M) y ↔ r < y) ↔ r = threshold G c M := by
  simp_rw [escape hg hc hm]
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt fun d => lt_irrefl _ ((e r).mp d))
      (le_of_not_gt fun d => lt_irrefl _ ((e _).mpr d))
  rintro rfl _
  rfl

theorem regular (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) :
    Regular c (threshold G c M) P ↔ P = period G c M :=
  regular_iff hc (by unfold threshold; positivity)

theorem thermometer (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (hk : 0 < k)
    (smooth : Regular c (threshold G c M) P) (h : ℝ) :
    kmsTemperature h k P = h*c^3 / (8*π*G*M*k) := by
  rw [(regular hg hc hm).mp smooth]
  exact hawking_temperature G h c k M hg hc hk hm

theorem integrate (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (hh : 0 < h) (hk : 0 < k)
    {f : ℝ → ℝ} (smooth : ∀ x ∈ Ioc (0:ℝ) M, Regular c (threshold G c x) (f x)) :
    heat c h k M f = 4*π*k*G*M^2/(h*c) := by
  unfold heat
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x => (8*π*k*G/(h*c))*x) ?_,
    ← intervalIntegral.integral_of_le hm.le,intervalIntegral.integral_const_mul,integral_id]
  · ring
  intro x hx
  have hx' := hx.1
  have hd : HasDerivAt (fun a => a*c^2) (c^2) x := by
    simpa using (hasDerivAt_id' x).mul_const (c^2)
  dsimp only
  rw [hd.deriv,thermometer hg hc hx' hk (smooth x hx)]
  have := pi_pos
  field_simp

theorem value (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (hh : 0 < h) (hk : 0 < k) :
    thermal G h c k M = 4*π*k*G*M^2/(h*c) :=
  integrate hg hc hm hh hk fun _ hx => (regular hg hc hx.1).mpr rfl

theorem area_law (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (hh : 0 < h) (hk : 0 < k)
    (boundary : ∀ y : ℝ, Escapes (lengthMass G c M) y ↔ r < y) :
    thermal G h c k M = k*sphereArea r / (4*(G*h/c^3)) := by
  rw [value hg hc hm hh hk, (unique_threshold hg hc hm).mp boundary,sphere_area,threshold]
  field_simp
  ring

/-- No supplied radius, temperature, entropy function or coefficient. -/
theorem schwarzschild (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (hh : 0 < h) (hk : 0 < k) :
    ∃! r, (∀ y, Escapes (lengthMass G c M) y ↔ r < y) ∧
      (∃! t, Regular c r t ∧ kmsTemperature h k t = h*c^3/(8*π*G*M*k)) ∧
      thermal G h c k M = k*sphereArea r/(4*(G*h/c^3)) := by
  have b := (unique_threshold hg hc hm).mpr rfl
  have d := (regular hg hc hm).mpr rfl
  exact ⟨_,⟨b,⟨_,⟨d,thermometer hg hc hm hk d h⟩,fun _ e => (regular hg hc hm).mp e.1⟩,
    area_law hg hc hm hh hk b⟩,fun _ e => (unique_threshold hg hc hm).mp e.1⟩

end
end Theory.Spherical
