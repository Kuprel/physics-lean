import math.EventRadialSource
import math.EventRadialInverse

/-!
# A source test using clocks and light

Multiply the mixed Einstein tensor by squared radius. With the
zero-cosmological-constant Einstein equation and positive coupling
its entries are proportional to minus the density and the three
principal pressures. The inequalities are hypotheses on the metric.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics

namespace Factor
variable {G : Exterior} (U : Factor G)

def pressure (r : ℝ) :=
  U.D r * (G.F (r^2)+2*r^2*G.A (r^2)) - 1
def density (r : ℝ) :=
  -U.pressure r - 2*r*U.E r*G.F (r^2)
def transverse (r : ℝ) :=
  U.D r*r^2*(3*G.A (r^2)+2*r^2*G.J (r^2)) +
    U.E r*r*(G.F (r^2)+r^2*G.A (r^2))
def Dominant := ∀ r > √G.h, 0 ≤ U.density r ∧
  |U.pressure r| ≤ U.density r ∧ |U.transverse r| ≤ U.density r

theorem source_at {r : ℝ} (p : 0 < r) :
    r^2 • source r⁻¹ (G.F (r^2)) (U.D r) (r*G.A (r^2))
      (G.A (r^2)+2*r^2*G.J (r^2)) (U.E r) =
      ![-U.density r,U.pressure r,U.transverse r,U.transverse r] := by
  funext i
  fin_cases i <;> simp [source,density,pressure,transverse] <;> field_simp <;> ring

theorem radial_null {r : ℝ} (p : √G.h < r) :
    0 ≤ U.density r+U.pressure r ↔ U.E r ≤ 0 := by
  have z := radial_pos p
  have m := lapse_pos p
  rw [density,show -U.pressure r-2*r*U.E r*G.F (r^2)+U.pressure r =
    -(2*r*G.F (r^2))*U.E r by ring]
  rw [neg_mul,neg_nonneg]
  simpa using (mul_le_mul_iff_right₀ (show 0 < 2*r*G.F (r^2) by positivity)
    (b:=U.E r) (c:=0))

theorem decreases (n : U.Dominant) : AntitoneOn U.D (Ioi (√G.h)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ h => (U.deriv _ h).continuousAt.continuousWithinAt
  · exact fun _ h => (U.deriv _ (interior_subset h)).differentiableAt.differentiableWithinAt
  intro r h
  have p : √G.h < r := interior_subset h
  have k := (abs_le.mp (n r p).2.1).1
  rw [(U.deriv r p).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) ((U.radial_null p).mp (by linarith only [k]))

end Factor

def Record.radialPressure (R : Record) := R.inverseRadial+2*R.x*slope R.table-1

namespace Match
variable {G : Exterior} {U : Factor G} {R B : Record} {F J : Flash G} (h : Match R U F)
include h

theorem pressure : R.radialPressure = U.pressure F.o := by
  rw [Record.radialPressure,h.radial,h.location,h.readings.1,Factor.pressure,Flash.x]
  ring

theorem compare (g : Match B U J) (l : R.x < B.x) (n : U.Dominant) :
    B.weightedPeak ≤ R.weightedPeak := by
  have p := F.inner.trans F.span
  have q := J.inner.trans J.span
  rw [h.location,g.location,Flash.x,Flash.x] at l
  have z : F.o ≤ J.o :=
    (sq_le_sq₀ (radial_pos p).le (radial_pos q).le).mp l.le
  rw [g.scale,h.scale]
  exact mul_le_mul_of_nonneg_right (U.decreases n p q z) (G.rising _ G.hp.le).le

end Match
end
end Theory.EventGeometry.Spherical.Radial
