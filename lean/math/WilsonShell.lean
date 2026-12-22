import math.WilsonAxes

/-!
# A finite set of directions for comparing a shell from two separated centres

Take the centres at zero and L times the fourth axis. For each
direction we use a normal for separating the shell from the centres
and a direction for moving the far centre. The latter keeps the two
centres separated along its own axis throughout the move.
-/

set_option autoImplicit false

namespace Theory.WilsonShell
noncomputable section
open WilsonAxes Filter Topology Set
open scoped InnerProductSpace

abbrev Point := Vec (Fin 4)

def up : Point := axis 3

/-- A rational tilt of the first coordinate direction. -/
def tilt : Point :=
  (999999/1000001:ℝ) • axis 0 + (2000/1000001:ℝ) • axis 3

def slant : Point := (-3/5:ℝ) • axis 0 + (4/5:ℝ) • axis 3

@[simp] theorem axis_entry (i j : Fin 4) : axis i j = if j = i then (1:ℝ) else 0 := by
  simp [axis]

theorem plane_norm (a b : ℝ) (h : a^2 + b^2 = 1) :
    ‖a • axis (0 : Fin 4) + b • axis 3‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_smul_left,inner_smul_left]
  simp (config := { decide := true })
  nlinarith

theorem tilt_norm : ‖tilt‖ = 1 := plane_norm _ _ (by norm_num)

theorem slant_norm : ‖slant‖ = 1 := plane_norm _ _ (by norm_num)

theorem tilt_dot (x : Point) : ⟪tilt,x⟫_ℝ = 999999/1000001 * x 0 + 2000/1000001 * x 3 := by
  simp [tilt,inner_add_left,inner_smul_left]

theorem tilt_slant : ⟪tilt,slant⟫_ℝ = -2991997/5000005 := by
  rw [tilt_dot]
  norm_num [slant,show (3:Fin 4) ≠ 0 by decide,show (0:Fin 4) ≠ 3 by decide]

inductive Sector where
  | east | west | north | south | front | back | forward | reverse
  deriving DecidableEq

instance : Fintype Sector where
  elems := {.east,.west,.north,.south,.front,.back,.forward,.reverse}
  complete i := by cases i <;> decide

namespace Sector

def normal : Sector → Point
  | east => axis 0
  | west => -axis 0
  | north => axis 1
  | south => -axis 1
  | front => axis 2
  | back => -axis 2
  | forward => tilt
  | reverse => -tilt

def step : Sector → Point
  | forward => slant
  | _ => up

variable (i : Sector)

@[simp] theorem unit_normal : ‖i.normal‖ = 1 := by
  cases i <;> simp [normal,tilt_norm]

@[simp] theorem unit_step : ‖i.step‖ = 1 := by
  cases i <;> simp [step,up,slant_norm]

theorem advance : 3/4 ≤ ⟪i.step,up⟫_ℝ := by
  cases i <;> norm_num [step,slant,up,show (3:Fin 4) ≠ 0 by decide]

theorem clear (L t : ℝ) (h : 0 ≤ L) (a : L/256 ≤ t) :
    ⟪i.normal,L • up + t • i.step⟫_ℝ ≤ 0 := by
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  cases i <;> simp (config := { decide := true }) [normal,step,tilt_slant,up,inner_neg_left] <;>
    norm_num [tilt,show (3:Fin 4) ≠ 0 by decide] <;> linarith

def mate : Sector → Sector
  | north | south => front
  | _ => north

theorem orthogonal : ⟪i.normal,i.mate.normal⟫_ℝ = 0 := by
  cases i <;> simp (config := {decide := true}) [mate,normal,inner_neg_left,tilt]

def bridge (L : ℝ) := (L/16) • (i.normal + i.mate.normal)

def anchor (L : ℝ) := (L/16) • (north.normal + front.normal)

theorem bridge_norm {u v : Point} (p : ‖u‖ = 1) (q : ‖v‖ = 1) {L : ℝ} (h : 0 ≤ L) :
    ‖(L/16) • (u+v)‖ ≤ L/8 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have a := norm_add_le_of_le p.le q.le
  nlinarith

end Sector

end
end Theory.WilsonShell
