import math.EventHaloStress
import math.EventFiniteCorrection

/-!
# An explicit one-sided energy margin for the halo

Between radii 19 and 21, the dominant energy inequalities hold
for every positive D at most 1.008 with nonpositive derivative.
There is no lower bound on the derivative in this test.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics

variable {r : ℝ}

theorem bounds (h : r ∈ window 20) : 19 ≤ r ∧ r ≤ 21 := by
  norm_num [window] at h
  exact h

theorem terms (p : 0 < r) :
    Halo.model.F (r^2)+2*r^2*Halo.model.A (r^2) = 1-Halo.b r ∧
      r^2*(3*Halo.model.A (r^2)+2*r^2*Halo.model.J (r^2)) = Halo.c r ∧
      Halo.b r - Halo.c r = 144/(r+4)^3 := by
  simp only [Halo.model,sqrt_sq p.le,Halo.f,Halo.a,Halo.j,Halo.b,Halo.c]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem slack (h : r ∈ window 20) {d : ℝ} (a : 0 ≤ d) (b : d ≤ 1.008) :
    d*(1-Halo.b r)+d*Halo.c r < 1 := by
  obtain ⟨x,y⟩ := bounds h
  have p : 0 < r := by linarith
  have e : 144/25^3 ≤ 144/(r+4)^3 := by
    gcongr
    linarith
  rw [← (terms p).2.2] at e
  linarith only [mul_le_mul_of_nonneg_left e a,b]

theorem room (V : Factor Halo.model) (h : r ∈ window 20) (b : V.D r ≤ 1.008)
    (e : V.E r ≤ 0) : 0 ≤ V.density r ∧
      |V.pressure r| ≤ V.density r ∧ |V.transverse r| ≤ V.density r := by
  obtain ⟨x,y⟩ := bounds h
  have w : √Halo.model.h < r := by norm_num [Halo.model]; linarith
  have v : Halo.model.p < r^2 := by
    change (64:ℝ) < r^2
    nlinarith
  have q := Halo.model.intercept_pos v
  have p := radial_pos w
  have k := V.pos r w
  have a := lapse_pos w
  have j := Halo.model.rising _ (inside w).le
  have c : 0 < V.D r*Halo.c r := by unfold Halo.c; positivity
  have i := slack h k.le b
  have d : V.pressure r = V.D r*(1-Halo.b r)-1 := by rw [Factor.pressure,(terms p).1]
  have t : V.transverse r = V.D r*Halo.c r +
      V.E r*r*(Halo.model.F (r^2)+r^2*Halo.model.A (r^2)) := by
    rw [Factor.transverse,mul_assoc (V.D r),(terms p).2.1]
  have g := mul_nonpos_of_nonpos_of_nonneg e p.le
  have o := mul_nonpos_of_nonpos_of_nonneg g a.le
  have z := mul_nonpos_of_nonpos_of_nonneg g (mul_nonneg (sq_nonneg r) j.le)
  have l := mul_nonpos_of_nonpos_of_nonneg g q.le
  unfold Exterior.Q at l
  rw [Factor.density,t,d,abs_le,abs_le]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [c,i,o,z,l]

theorem margin (h : r ∈ window 20) {x : ℝ} (v : 399/400 ≤ x) :
    Halo.d r / x^2 ≤ 1.008 := by
  have b := (bounds h).1
  have e : Halo.e r ≤ 1/(19:ℝ)^2 := by
    rw [Halo.e]
    gcongr
  rw [Halo.d,div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < x))]
  linarith only [e,pow_le_pow_left₀ (by norm_num) v 2]

theorem declining (h : r ∈ window 20) {x y : ℝ} (v : 399/400 ≤ x)
    (e : -(1/10000) ≤ y) : (-Halo.e r/r)/x^2 - Halo.d r*y/x^3 ≤ 0 := by
  obtain ⟨l,u⟩ := bounds h
  have p : 0 < r := by linarith
  have q : 0 < x := by linarith
  have b : r^3+r ≤ 21^3+21 := by gcongr
  have z := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ r^3+r)
  rw [Halo.d,Halo.e]
  field_simp
  linarith only [v,z,b]

end
end Theory.EventGeometry.Spherical.Radial.Perturb
