import math.BMNMode
import math.BMNTangent
import Mathlib.Tactic.Module

/-!
# A corrected standing wave for the two-loop Hamiltonian
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ}

def turn (J : ℕ) (θ : ℝ) := -8*sin θ^3*cos θ / ((J:ℝ)+1)

def correction (J : ℕ) (θ : ℝ) :=
  turn J θ • tangent J θ + (eigen θ * cos ((J:ℝ)*θ)/4) • edge J

def shift (J : ℕ) (θ : ℝ) :=
  -64*sin θ^4 - 256*sin θ^4*cos θ^2 / ((J:ℝ)+1)

theorem correction_edge (J n : ℕ) :
    turn J (angle J n)*pressure J (angle J n) -
    eigen (angle J n)^2*cos ((J:ℝ)*angle J n)/4 = 0 := by
  rw [pressure,resonance,boundary_value,eigen,turn]
  field_simp
  ring

theorem correction_bulk (J : ℕ) (θ : ℝ) :
    turn J θ*velocity θ - eigen θ^2/4 = shift J θ := by
  unfold turn velocity eigen shift
  ring

theorem cancellation (hJ : 2 ≤ J) (n : ℕ) :
    let θ := angle J n
    first J *ᵥ correction J θ + second J *ᵥ standing J θ =
      eigen θ • correction J θ + shift J θ • standing J θ := by
  dsimp only
  have h :
      let θ := angle J n
      first J *ᵥ correction J θ + second J *ᵥ standing J θ - eigen θ • correction J θ =
        (turn J θ*velocity θ - eigen θ^2/4) • standing J θ +
        (turn J θ*pressure J θ - eigen θ^2*cos ((J:ℝ)*θ)/4) • edge J := by
    dsimp only
    rw [contact,length_eigen hJ,correction]
    simp only [mulVec_add,mulVec_smul,tangent_equation hJ,length_eigen hJ,endpoint]
    module
  dsimp only at h
  rw [correction_bulk,correction_edge,zero_smul,add_zero] at h
  rw [add_comm (eigen _ • _),← sub_eq_iff_eq_add]
  exact h

theorem EvenLine.add {u v : Line J} (hu : EvenLine u) (hv : EvenLine v) :
    EvenLine (u+v) := by
  intro p hp
  rw [read_add,read_add,hu p hp,hv p hp]

theorem EvenLine.smul {u : Line J} (hu : EvenLine u) (r : ℝ) :
    EvenLine (r • u) := by
  intro p hp
  rw [read_scale,read_scale,hu p hp]

theorem edge_even (J : ℕ) : EvenLine (edge J) := by
  intro p hp
  rw [read_at _ (Nat.sub_le J p),read_at _ hp]
  simp only [edge,show J-p = 0 ∨ J-p = J ↔ p = 0 ∨ p = J by omega]

theorem correction_even (J : ℕ) (θ : ℝ) : EvenLine (correction J θ) :=
  ((tangent_even J θ).smul _).add ((edge_even J).smul _)

end
end Theory.PlaneWave
