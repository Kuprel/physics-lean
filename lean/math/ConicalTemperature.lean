import math.ConicalMetric
import math.BTZReadings

/-!
# Temperature from the four-dimensional Euclidean metric

The static radial-time block is r times (f dτ² + dr²/f) after analytic
continuation. In a radial coordinate x, proper radius to first order
is √p x. The radial test verifies that normalization independently.
We then require thermal circumference divided by radius to tend to 2π.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Filter Topology

def parameter (L p q : ℝ) := (p^2+q^2)/L^2
def momentum (L p q : ℝ) := p*q/L
def redshift (L p q : ℝ) := lapse L (parameter L p q) (momentum L p q)
def temperature (L p q : ℝ) := (p^2-q^2)/(L^2*p)/(2*π)
def radius (L p q x : ℝ) := √(p^2 + ((p^2-q^2)/L^2)*x^2)

def radialSq (L p q x : ℝ) :=
  let y := radius L p q x
  y / p * ((deriv (radius L p q) x)^2 / redshift L p q y)

def slopeSq (L p q x : ℝ) :=
  let y := radius L p q x
  y*redshift L p q y/(p*x^2)

def Regular (L p q T : ℝ) : Prop :=
  0 < T ∧ Tendsto (radialSq L p q) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x => √(slopeSq L p q x)/T) (𝓝[>] 0) (𝓝 (2*π))

variable {L G M J p q r T : ℝ}

theorem parameters (h : BTZQuotient.Radii L G M J p q) (hL : 0 < L) :
    parameter L p q = 8*G*M ∧ momentum L p q = 4*G*J := by
  rw [parameter,momentum,h.mass,h.spin]
  constructor <;> field_simp

theorem factor (hL : 0 < L) (hr : 0 < r) (p q : ℝ) :
    redshift L p q r = (r^2-p^2)*(r^2-q^2)/(L^2*r^2) := by
  unfold redshift parameter momentum lapse profile
  field_simp
  ring

theorem radius_limit (hq : |q| < p) (L : ℝ) :
    Tendsto (radius L p q) (𝓝[>] 0) (𝓝 p) := by
  have hp := (abs_nonneg _).trans_lt hq
  have d : Continuous (radius L p q) := by unfold radius; fun_prop
  have a : radius L p q 0 = p := by simp [radius,Real.sqrt_sq hp.le]
  simpa only [a] using d.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto

theorem radial_limit (hq : |q| < p) (hL : 0 < L) :
    Tendsto (radialSq L p q) (𝓝[>] 0) (𝓝 1) := by
  have hp := (abs_nonneg _).trans_lt hq
  have a : BTZQuotient.Radii L 1 (BTZ.mass L 1 p q) (BTZ.spin L 1 p q) p q :=
    ⟨hq.le,by rw [BTZ.mass]; field_simp,by rw [BTZ.spin]; field_simp⟩
  have b : redshift L p q = BTZ.lapse L 1 (BTZ.mass L 1 p q) (BTZ.spin L 1 p q) := by
    unfold redshift
    rw [(parameters a hL).1,(parameters a hL).2]
    rfl
  have c := ((radius_limit hq L).div_const p).mul (BTZReadings.radial_limit hL one_pos hq)
  rw [div_self hp.ne',one_mul] at c
  unfold radialSq
  simp_rw [b]
  exact c

theorem slope_formula (hq : |q| < p) (hL : 0 < L) {x : ℝ} (hx : 0 < x) :
    slopeSq L p q x = ((p^2-q^2)/L^2)^2 * (1+x^2/L^2)/(p*radius L p q x) := by
  have hp := (abs_nonneg _).trans_lt hq
  have hr : 0 < radius L p q x := (BTZReadings.chart hL hq x).1
  have er : radius L p q x ^ 2 = p^2 + ((p^2-q^2)/L^2)*x^2 :=
    (BTZReadings.chart hL hq x).2.1
  dsimp only [slopeSq]
  rw [factor hL hr]
  field_simp
  rw [er]
  field_simp
  ring

theorem slope_limit (hq : |q| < p) (hL : 0 < L) :
    Tendsto (fun x => √(slopeSq L p q x)) (𝓝[>] 0) (𝓝 ((p^2-q^2)/(L^2*p))) := by
  have hp := (abs_nonneg _).trans_lt hq
  have g := BTZReadings.gap hq
  have b : Tendsto (fun x : ℝ => 1+x^2/L^2) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun x : ℝ => 1+x^2/L^2) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have c := ((b.const_mul (((p^2-q^2)/L^2)^2)).div ((radius_limit hq L).const_mul p)
    (by positivity)).sqrt
  rw [show ((p^2-q^2)/L^2)^2*1/(p*p) = ((p^2-q^2)/(L^2*p))^2 by ring,
      Real.sqrt_sq (by positivity)] at c
  apply c.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_formula hq hL (show 0 < x from hx)]
  rfl

theorem regular_iff (hq : |q| < p) (hL : 0 < L) :
    Regular L p q T ↔ T = temperature L p q := by
  have hp := (abs_nonneg _).trans_lt hq
  have g := BTZReadings.gap hq
  have a := (slope_limit hq hL).div_const T
  constructor
  · rintro ⟨t,_,r0⟩
    rw [temperature,(div_eq_iff t.ne').mp (tendsto_nhds_unique a r0)]
    field_simp
  rintro rfl
  have h : 0 < (p^2-q^2)/(L^2*p) := by positivity
  refine ⟨by unfold temperature; positivity,radial_limit hq hL,?_⟩
  rwa [temperature,div_div_cancel₀ h.ne'] at a

end
end Theory.ThermalSphere
