import math.EventOrbitLab

/-!
# Predicting light from untimed probability records

Each event carries a three-axis Jacobi report. Time, the two positive
tidal eigenvalues and the shadow radii are functions of those records.
The radius calculation on the geometric side uses the allowed radial
velocities of null rays and the observer's orthonormal frame.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Real Matrix JacobiEvolution JacobiEvolution.Coupled Set
open scoped Matrix.Norms.Operator

def angle (x : ℝ) := arcsin (√x)

theorem angle_eq {a : ℝ} (h : a ∈ Ioo 0 (π/2)) : angle (sin a ^ 2) = a := by
  have p := Real.pi_pos
  rw [angle,sqrt_sq (sin_nonneg_of_nonneg_of_le_pi h.1.le (by linarith [h.2])),
    arcsin_sin (by linarith [h.1]) h.2.le]

variable {E : Type*} {j : Fin 3} {P : E → Report 3} {C D : Circle} {τ σ : E → ℝ}

/-- Predicted angular radius for the freely orbiting observer. -/
def predict (j : Fin 3) (P : E → Report 3) (e : E) :=
  angle (orbiting (reading j P e))

/-- Predicted angular radius for a static observer at the same event. -/
def atRest (j : Fin 3) (P : E → Report 3) (e : E) :=
  angle (hovering (reading j P e))

namespace Lab
variable (d : Lab j P C τ)
include d

theorem clocks_and_light (e : E) :
    time j P = τ ∧ reading j P e ∈ Ioo (0:ℝ) 1 ∧
    mass (measured j P e) = C.m ∧ distance (measured j P e) = C.r ∧
    area (measured j P e) = Schwarzschild.sphereArea (2*C.m) ∧
    (0 ≤ Orbit.second C.m 1 C.momentum C.r ↔ 1/2 ≤ reading j P e) ∧
    (sin (C.radius hover)^2 = hovering (reading j P e)) ∧
    (sin (C.radius C.rider)^2 = orbiting (reading j P e)) := by
  have h := d.measured_frame e
  exact ⟨d.clock,h.ratio_range,h.mass_eq,h.distance_eq,h.area_eq,h.stable,h.light⟩

theorem angle_rider (e : E) : predict j P e = C.radius C.rider := by
  rw [predict,reading,← (d.measured_frame e).light.2,angle_eq (C.radius_range _)]

theorem angle_hover (e : E) : atRest j P e = C.radius hover := by
  rw [atRest,reading,← (d.measured_frame e).light.1,angle_eq (C.radius_range _)]

theorem predicted_cap (e : E) (v : Sky) :
    C.shadow C.rider v ↔ cos (predict j P e) ≤ (C.center C.rider).dot v := by
  rw [d.angle_rider,C.cap]

theorem unique (b : Lab j P D σ) : C = D ∧ τ = σ := by
  have e : Nonempty E := by
    obtain ⟨_,_,h⟩ := b
    exact ⟨h.launch.choose⟩
  have k := d.measured_frame e.some
  have l := b.measured_frame e.some
  have mm := k.mass_eq.symm.trans l.mass_eq
  have rr := k.distance_eq.symm.trans l.distance_eq
  refine ⟨?_,d.clock.symm.trans b.clock⟩
  cases C
  cases D
  congr

theorem at_half (e : E) (k : reading j P e = 1/2) :
    C.r = 6*C.m ∧ Orbit.second C.m 1 C.momentum C.r = 0 ∧
    C.radius hover = π/4 ∧ sin (C.radius C.rider)^2 = 3/7 := by
  have eq := k
  rw [d.recovered,Circle.z,Circle.u] at eq
  have hr := C.hr
  field_simp at eq
  have r : C.r = 6*C.m := by linarith
  refine ⟨r,(Orbit.stability C.hm hr C.circular).2.mpr r,?_,?_⟩
  · change ratio (measured j P e) = 1/2 at k
    have h : sin (C.radius hover)^2 = sin (π/4)^2 := by
      rw [(d.measured_frame e).light.1,k,
        sin_pi_div_four,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num [hovering]
    rw [← angle_eq (C.radius_range hover),h,angle_eq]
    exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  · change ratio (measured j P e) = 1/2 at k
    rw [(d.measured_frame e).light.2,k]
    norm_num [orbiting]

end Lab

/-- Each model admits a real probability experiment on an open branch. -/
theorem possible (C : Circle) (j : Fin 3) (Q : Mat) (h : Q * Qᵀ = 1) :
    ∃ (I : Set ℝ) (P : I → Report 3), (0:ℝ) ∈ I ∧ Lab j P C Subtype.val := by
  obtain ⟨I,d⟩ := some_branch j (C.experiment Q)
  obtain ⟨i,hi⟩ := d.launch
  exact ⟨I,_,hi ▸ i.property,Q,h,d⟩

end
end Theory.EventGeometry.Orbital
