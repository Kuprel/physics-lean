import math.EventSphericalJet
import math.EventOrbitSpectrum

/-!
# Circular data for an unknown lapse

For a lapse F as a function of squared radius, a is its first
derivative. Thus r*a is half the ordinary radial derivative, and l
is half the ordinary second derivative. The positive quantities q
and a permit the circular orbit. The last two inequalities separate
the three tidal eigenvalues.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital Matrix

structure Site where
  r : ℝ
  f : ℝ
  a : ℝ
  l : ℝ
  hr : 0 < r
  ha : 0 < a
  hq : 0 < f-r^2*a
  hsmall : f-r^2*a < 1
  bending : l < a

namespace Site
variable (S : Site)

def q := S.f-S.r^2*S.a
def speed := S.r*√S.a/√S.q
def rider : Observer :=
  ⟨√(1+S.speed^2),S.speed,sqrt_pos.mpr (by positivity),sq_sqrt (by positivity)⟩

def vertical := S.a/S.q
def radial := S.a+(S.l-S.a)*S.rider.g^2
def tides : Mat := Matrix.diagonal ![S.radial,S.vertical,S.a]
def spin := √S.a
def generator : Mat := !![0,0,S.spin; 0,0,0; -S.spin,0,0]

theorem positive : 0 < S.q := S.hq
theorem lapse_pos : 0 < S.f := by nlinarith [S.hq,mul_pos (sq_pos_of_pos S.hr) S.ha]
theorem spin_pos : 0 < S.spin := sqrt_pos.mpr S.ha
theorem spin_sq : S.spin^2 = S.a := sq_sqrt S.ha.le
theorem speed_sq : S.rider.w^2 = S.r^2*S.a/S.q := by
  change S.speed^2 = _
  rw [speed,div_pow,mul_pow,sq_sqrt S.ha.le,sq_sqrt S.positive.le]

theorem gamma_sq : S.rider.g^2 = S.f/S.q := by
  rw [S.rider.norm,S.speed_sq]
  have e := S.positive
  field_simp
  unfold q
  ring

theorem rate : √S.f*S.rider.w/S.r = S.spin*S.rider.g := by
  have x : 0 < S.rider.w := div_pos (mul_pos S.hr S.spin_pos) (sqrt_pos.mpr S.positive)
  have y := S.hr
  have z := S.positive
  rw [← sq_eq_sq₀ (by have := S.lapse_pos; positivity) (mul_pos S.spin_pos S.rider.pos).le,
    div_pow,mul_pow,mul_pow,S.speed_sq,S.gamma_sq,S.spin_sq,sq_sqrt S.lapse_pos.le]
  field_simp

theorem boost_rate : S.r*S.a*S.rider.g/√S.f = S.spin*S.rider.w := by
  have f := sqrt_pos.mpr S.lapse_pos
  have p := (div_eq_iff S.hr.ne').mp S.rate
  rw [div_eq_iff f.ne']
  linear_combination -S.spin*p - S.r*S.rider.g*S.spin_sq

theorem ordering : S.radial < S.a ∧ S.a < S.vertical := by
  constructor
  · unfold radial
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr S.bending) (sq_pos_of_pos S.rider.pos))
  · rw [vertical,lt_div_iff₀ S.positive]
    exact mul_lt_of_lt_one_right S.ha S.hsmall

theorem vertical_eq :
    S.a*S.rider.g^2+(1-S.f)*S.r⁻¹^2*S.rider.w^2 = S.vertical := by
  have r := S.hr
  have q := S.positive
  rw [S.speed_sq,S.gamma_sq,vertical]
  field_simp
  ring

theorem radial_eq : S.l*S.rider.g^2 - S.a*S.rider.w^2 = S.radial := by
  rw [radial,S.rider.norm]
  ring

end Site
end
end Theory.EventGeometry.Spherical
