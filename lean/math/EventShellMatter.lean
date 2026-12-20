import math.EventShellProfile
import math.EventRadialMatter

/-!
# The shell satisfies the dominant inequalities

Choose the free coefficient d to be the reciprocal of Z. This
sets the radial pressure to zero. The density is nonnegative
and the tangential pressure cannot exceed it because the
support of the matter lies at radii at least 5/2.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set Layer

variable {R r : ℝ}

def factor (R : ℝ) (h : Allowed R) : Factor (profile R h) where
  D r := (Z R r)⁻¹
  E r := -V R r / (2*Z R r^2)
  pos r _ := inv_pos.mpr (positive h r)
  deriv r _ := by
    apply ((dZ R r).inv (positive h r).ne').congr_deriv
    ring

theorem inputs (h : Allowed R) (b : 0 < r) :
    (profile R h).F (r^2) = f R r ∧ (profile R h).A (r^2) = a R r ∧
    (profile R h).J (r^2) = j R r := by
  simp only [profile,sqrt_sq b.le,and_self]

theorem pressure (h : Allowed R) (b : 0 < r) : (factor R h).pressure r = 0 := by
  obtain ⟨u,v,_⟩ := inputs h b
  have p := positive h r
  rw [Factor.pressure,u,v,a]
  change (Z R r)⁻¹ * _ - 1 = 0
  field_simp
  all_goals ring

theorem density (h : Allowed R) (b : 0 < r) :
    (factor R h).density r = r*V R r*f R r/Z R r^2 := by
  rw [Factor.density,pressure h b,(inputs h b).1]
  change -0-2*r*(-V R r/(2*Z R r^2))*f R r = _
  ring

theorem transverse (h : Allowed R) (b : 0 < r) :
    (factor R h).transverse r = r*V R r*(Z R r-f R r)/(4*Z R r^2) := by
  obtain ⟨u,v,w⟩ := inputs h b
  have p := positive h r
  rw [Factor.transverse,u,v,w]
  simp only [factor,j,a]
  field_simp
  ring

theorem outer (h : Allowed R) : √(profile R h).h = R := sqrt_sq h.positive.le

theorem dominant (h : Allowed R) : (factor R h).Dominant := by
  intro r hr
  rw [outer] at hr
  have b := h.positive.trans hr
  rw [pressure h b,density h b,transverse h b,abs_zero]
  rcases le_total r (5/2) with u|u
  · rw [V,(below u).2.2]
    simp
  have n := (V_bounds h r).1
  have w : 1/5 ≤ f R r := by
    apply le_trans _ (limits h hr.le).1
    have m : 2/r ≤ 4/5 := (div_le_iff₀ b).mpr (by linarith only [u])
    linarith only [m]
  have y := positive h r
  have z := (signs h hr.le).1
  have v : 0 ≤ f R r := by linarith only [w]
  rw [abs_of_nonneg (by positivity)]
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  linarith only [mul_nonneg n
    (show 0 ≤ 5*f R r-Z R r by linarith only [(Z_bounds h r).2,w])]

theorem in_shell (h : Allowed R) (b : R < 2) :
    0 < (factor R h).density (21/8) := by
  have v : 0 < gain R := div_pos (sub_pos.mpr b) (by linarith only [b])
  have z : 0 < V R (21/8) := by norm_num [V,second,cut]; positivity
  have p := positive h (21/8)
  have u : 0 < f R (21/8) := lt_of_lt_of_le (by norm_num)
    (limits h (show R ≤ 21/8 by linarith only [b])).1
  rw [density h (by norm_num)]
  positivity

end
end Theory.EventGeometry.Spherical.Radial.Shell
