import math.DiskBoundary
import math.VacuumGeometry

/-!
# Checks for the droplet limit

The observer has constant radius, constant global angles and unit
coordinate time rate. Its disk angle varies with time. This tests
the shift term as well as the diagonal terms of the metric.
-/
namespace DropletChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Droplet Real Filter Topology MeasureTheory
open Theory.MatrixOscillator (vacuumProfile transition)

def observer : Theory.Droplet.Path where
  time := id
  rho := fun _ => 1
  theta := fun _ => π/6
  psi := fun _ => 0
  left := fun _ => (1,0)
  right := fun _ => (1,0)
  left_unit := by simp [PoincareAdS.spaceSq, PoincareAdS.squares]
  right_unit := by simp [PoincareAdS.spaceSq, PoincareAdS.squares]

theorem regular (s : ℝ) : observer.Interior s := by
  constructor <;> simp [observer, Real.sin_pi_div_six]

theorem clock (s : ℝ) :
    Tendsto (fun n => observer.test (scaled n) s) atTop (𝓝 (-(cosh 1)^2)) := by
  have h := Theory.Droplet.Path.vacuum_product (regular s)
  rw [← Theory.Droplet.Path.disk_product (regular s)] at h
  have a := disk_global (regular s).radial (regular s).angular (observer.angle s)
    (deriv observer.time s) (deriv observer.rho s) (deriv observer.theta s)
    (deriv observer.psi s) (PoincareAdS.spaceSq (deriv observer.left s))
    (PoincareAdS.spaceSq (deriv observer.right s))
  have b : observer.test black s = -(cosh 1)^2 := by
    rw [Theory.Droplet.Path.test, (regular s).base_deriv.deriv]
    refine a.trans ?_
    simp [observer, global, PoincareAdS.spaceSq, PoincareAdS.squares]
  rwa [b] at h

example (n : ℕ) [NeZero n] (z : ℂ) :
    transition (n := n) [] [] z = (vacuumProfile n z : ℂ) := Husimi.self _ _

example (n : ℕ) [NeZero n] :
    0 < volume {z | 0 < vacuumProfile n z ∧ vacuumProfile n z < 1} := vacuum_gray n

example : (∫ z, |scaled 1 z - black z|) = 2 * π * Real.exp (-1) := by
  rw [l1_error one_ne_zero]
  simp [FermiEdge.deficit, FermiEdge.level]

example : Tendsto (extend black 1) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) :=
  boundary_rim norm_one

#print axioms MatrixOscillator.bulk_create
#print axioms MatrixOscillator.bulk_lower
#print axioms vacuum_gray
#print axioms sharp_error
#print axioms vacuum_equations
#print axioms disk_equations
#print axioms disk_exact
#print axioms disk_boundary_ae
#print axioms Theory.Droplet.Path.vacuum_product
#print axioms clock

end
end DropletChecks
