import math.EventFlashClock

/-!
# A free radial coefficient at a circular orbit

The true metric uses f = F and inverse radial coefficient d*f.
The earlier clock decoder can be used with the three local values
f, a and l all multiplied by d at the observation point. This is
a statement about local parameters, not the derivatives of d*f.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics

structure Factor (G : Exterior) where
  D : ℝ → ℝ
  E : ℝ → ℝ
  pos : ∀ r > √G.h, 0 < D r
  deriv : ∀ r > √G.h, HasDerivAt D (2*E r) r

def fixed (G : Exterior) (d : ℝ) (h : 0 < d) : Factor G :=
  ⟨fun _ => d,fun _ => 0,fun _ _ => h,fun _ _ => by simpa using hasDerivAt_const _ d⟩

def scale (S : Site) (d : ℝ) (p : 0 < d) (h : d*S.q < 1) : Site where
  r := S.r
  f := d*S.f
  a := d*S.a
  l := d*S.l
  hr := S.hr
  ha := mul_pos p S.ha
  hq := by have a := mul_pos p S.positive; unfold Site.q at a; linarith only [a]
  hsmall := by unfold Site.q at h; linarith only [h]
  bending := mul_lt_mul_of_pos_left S.bending p

namespace Factor
variable {G : Exterior} (U : Factor G) (F : Flash G)

def root (r : ℝ) := √(U.D r)
def small := U.D F.o*F.orbit.q < 1

theorem root_pos {r : ℝ} (h : √G.h < r) : 0 < U.root r := sqrt_pos.mpr (U.pos r h)
theorem root_sq {r : ℝ} (h : √G.h < r) : U.root r ^ 2 = U.D r := sq_sqrt (U.pos r h).le

theorem at_receiver : 0 < U.D F.o := U.pos _ (F.inner.trans F.span)

def site (h : U.small F) := scale F.orbit (U.D F.o) (U.at_receiver F) h

variable (h : U.small F)

theorem radius : (U.site F h).r = F.o := F.rider.1

theorem scaled : (U.site F h).q = U.D F.o * F.orbit.q := by
  simp only [Site.q,site,scale]
  ring

theorem vertical : (U.site F h).vertical = F.orbit.vertical := by
  rw [Site.vertical,Site.vertical,U.scaled]
  exact mul_div_mul_left _ _ (U.at_receiver F).ne'

theorem rider : (U.site F h).rider = F.orbit.rider := by
  have e : (U.site F h).speed = F.orbit.speed := by
    have v := U.at_receiver F
    rw [Site.speed,Site.speed,U.scaled,sqrt_mul v.le]
    change F.orbit.r * √(U.D F.o * F.orbit.a) / _ = _
    rw [sqrt_mul v.le]
    have w := sqrt_pos.mpr v
    field_simp
  simp only [Site.rider,e]

theorem spin : (U.site F h).spin = U.root F.o * F.ω := sqrt_mul (U.at_receiver F).le _

theorem redshift : √(U.site F h).q = U.root F.o * F.clock := by
  rw [U.scaled,sqrt_mul (U.at_receiver F).le,Flash.orbit,G.site_q]
  rfl

end Factor
end
end Theory.EventGeometry.Spherical.Radial
