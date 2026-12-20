import math.EventClockExceptions
import math.EventTimeFormula
import math.EventRayThreshold

/-!
# From a finite set of quantum probabilities to the light threshold

One function of 42 numbers returns the angular radius. The independent
ray calculation uses the energy and total angular momentum of an
arriving null direction, reduced to the orbital plane by spherical
symmetry. Passage is on the open exterior. Equality refers to the
conserved quantities of the photon circle.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix Real JacobiEvolution.Coupled

namespace Circle
variable (C : Circle) (O : Observer) (v : Sky)

def lightEnergy := C.lapse * O.T v

def lightMomentum :=
  let p := C.ingoing (O.ray v)
  √((Orbit.angular C.r (p 2))^2 + (Orbit.angular C.r (p 3))^2)

def threshold :=
  0 ≤ (C.ingoing (O.ray v)) 1 ∧
    (Ray.Passage C.m (C.lightEnergy O v) (C.lightMomentum O v) ∨
      Ray.Circular C.m (C.lightEnergy O v) (C.lightMomentum O v))

theorem threshold_iff : C.threshold O v ↔ C.shadow O v := by
  let p := C.ingoing (O.ray v)
  have a : 0 < C.lightEnergy O v := mul_pos C.lapse_pos (O.future v)
  have k : 0 ≤ (Orbit.angular C.r (p 2))^2 + (Orbit.angular C.r (p 3))^2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : (C.lightMomentum O v)^2 =
      (Orbit.angular C.r (p 2))^2 + (Orbit.angular C.r (p 3))^2 := sq_sqrt k
  have f : Orbit.energy C.m C.r (p 0) (p 1) = C.lightEnergy O v := C.energy (O.ray v)
  rw [threshold,Ray.passage_iff C.hm a,Ray.circular_iff C.hm,← le_iff_lt_or_eq,e]
  unfold shadow
  dsimp only
  rw [C.allowed_iff k,f]

end Circle

namespace Solver

def fraction (p : Snapshot) := small (omega p) / large (omega p) (force p)
def angularRadius (p : Snapshot) := angle (orbiting (fraction p))

variable {p : Snapshot} {C : Circle} {t : ℝ}

theorem tides (d : Observed p C t) (g : Full.Good p) :
    small (omega p) = C.a ∧ large (omega p) (force p) = C.b ∧ fraction p = C.z := by
  obtain ⟨Q,o,e⟩ := d
  obtain ⟨w,k⟩ := recovered g o e
  rw [fraction,w,k,small_change o,large_change o,small_eq,large_eq,C.quotient]
  exact ⟨rfl,rfl,rfl⟩

theorem prediction (d : Observed p C t) (h : determinant p.1.B ≠ 0) :
    elapsed p = t ∧ fraction p = 1-3*C.m/C.r ∧ angularRadius p = C.radius C.rider ∧
    (∀ v, C.threshold C.rider v ↔ cos (angularRadius p) ≤ (C.center C.rider).dot v) := by
  have g := (test p).mpr h
  have r := (tides d g).2.2
  have k : angularRadius p = C.radius C.rider := by
    rw [angularRadius,r,orbiting,← C.rider_radius,angle_eq (C.radius_range _)]
  refine ⟨elapsed_eq g d,?_,k,fun v => ?_⟩
  · rw [r,Circle.z,Circle.u,mul_div_assoc]
  · rw [C.threshold_iff,k,C.cap]

theorem half (d : Observed p C t) (h : determinant p.1.B ≠ 0) (q : fraction p = 1/2) :
    C.r = 6*C.m ∧ sin (angularRadius p)^2 = 3/7 ∧ sin (C.radius hover)^2 = 1/2 := by
  have a := (tides d ((test p).mpr h)).2.2.symm.trans q
  have k := a
  rw [Circle.z,Circle.u] at k
  have u := C.hr
  field_simp at k
  rw [(prediction d h).2.2.1,C.rider_radius,C.hover_radius,a]
  exact ⟨by linarith,by norm_num,by norm_num⟩

end Solver
end
end Theory.EventGeometry.Orbital
