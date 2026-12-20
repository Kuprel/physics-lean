import math.EventShortResponse
import math.EventOrbitSpin
import math.EventClocksLight

/-!
# A clock and a shadow from a single set of 42 probabilities

The record is two three-axis reports at one unknown endpoint relative
to the preparation. Neither intermediate records nor a cycle count are
used. The reconstruction is conditional on the circular Jacobi model.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix Real Filter Set Topology JacobiEvolution JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

theorem simple_rigid {m : ℕ} {d : Fin m → ℝ} (inj : Function.Injective d) :
    Full.Rigid (Matrix.diagonal d) := by
  intro Z s k
  ext i j
  by_cases h : i = j
  · subst j
    have e := congrArg (fun T : Screen m => T i i) s
    simp only [Matrix.transpose_apply,Matrix.neg_apply] at e
    rw [Matrix.zero_apply]
    linarith
  · have e := congrArg (fun T : Screen m => T i j) k
    simp only [diagonal_mul,mul_diagonal] at e
    rw [mul_comm (Z i j)] at e
    exact (mul_eq_mul_right_iff.mp e).resolve_left (inj.ne h)

theorem Circle.rigid (C : Circle) : Full.Rigid (diagonal C.a C.b) := by
  apply simple_rigid
  intro i j
  have a := C.a_pos
  have b := C.a_lt_b
  fin_cases i <;> fin_cases j <;> simp <;> linarith

abbrev Snapshot := Full.Record 3

def Observed (p : Snapshot) (C : Circle) (t : ℝ) :=
  ∃ Q : Mat, Q * Qᵀ = 1 ∧ p = Full.sample (C.experiment Q) t

def signal (p : Snapshot) := ratio (Full.initialForce p)
def orbitAngle (p : Snapshot) := angle (orbiting (signal p))
def staticAngle (p : Snapshot) := angle (hovering (signal p))

namespace Observed
variable {p : Snapshot} {C D : Circle} {t u : ℝ}
  (d : Observed p C t) (g : Full.Good p)
include d g

theorem recover : Full.clock p = t ∧ InFrame (Full.initialForce p) C := by
  obtain ⟨Q,o,rfl⟩ := d
  have h := C.rotating Q o
  have s := C.rotation_skew Q
  refine ⟨Full.read_time h s g (C.hasDrift Q o),?_⟩
  rw [(Full.recover h s g).2]
  exact C.in_frame Q o 0

theorem unique (f : Observed p D u) : C = D ∧ t = u := by
  obtain ⟨ct,k⟩ := d.recover g
  obtain ⟨cu,l⟩ := f.recover g
  have mm := k.mass_eq.symm.trans l.mass_eq
  have rr := k.distance_eq.symm.trans l.distance_eq
  refine ⟨?_,ct.symm.trans cu⟩
  cases C
  cases D
  congr

theorem clock_and_light :
    Full.clock p = t ∧ signal p = C.z ∧
    mass (Full.initialForce p) = C.m ∧ distance (Full.initialForce p) = C.r ∧
    area (Full.initialForce p) = Schwarzschild.sphereArea (2*C.m) ∧
    (0 ≤ Orbit.second C.m 1 C.momentum C.r ↔ 1/2 ≤ signal p) ∧
    staticAngle p = C.radius hover ∧ orbitAngle p = C.radius C.rider := by
  obtain ⟨ct,k⟩ := d.recover g
  refine ⟨ct,k.ratio_eq,k.mass_eq,k.distance_eq,k.area_eq,k.stable,?_,?_⟩
  · rw [staticAngle,signal,← k.light.1,angle_eq (C.radius_range _)]
  · rw [orbitAngle,signal,← k.light.2,angle_eq (C.radius_range _)]

theorem sky (v : Sky) :
    C.shadow C.rider v ↔ cos (orbitAngle p) ≤ (C.center C.rider).dot v := by
  rw [(d.clock_and_light g).2.2.2.2.2.2.2,C.cap]

end Observed

/-- The endpoint test succeeds for every sufficiently short nonzero
duration, for every circle and every initial orientation. -/
theorem usable (C : Circle) (Q : Mat) (o : Q * Qᵀ = 1) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      let p := Full.sample (C.experiment Q) t
      Full.Good p ∧ Observed p C t ∧ Full.clock p = t ∧ orbitAngle p = C.radius C.rider := by
  have r : Full.Rigid ((C.experiment Q).K 0) := by
    change Full.Rigid (C.matrix Q 0)
    rw [Circle.matrix,C.rotate_zero,one_mul]
    exact C.rigid.rotate Q o
  filter_upwards [Full.good_near _ r] with t g
  have d : Observed (Full.sample (C.experiment Q) t) C t := ⟨Q,o,rfl⟩
  exact ⟨g,d,(d.recover g).1,(d.clock_and_light g).2.2.2.2.2.2.2⟩

end
end Theory.EventGeometry.Orbital
