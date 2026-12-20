import math.ConicalCalibration
import math.ConicalEscape
import math.ConicalTemperature

/-!
# Matching the signed charges and locating the spherical horizon

The signed inner root changes sign when the two excitation levels
are interchanged. The outer root, the mass and the surface area are
invariant. The directions of the electric field are distinguished.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real

def chiral (n : ℕ) (x : ℝ) := √(12*x/n)
def outer (n : ℕ) (L E F : ℝ) := L*(chiral n E+chiral n F)
def innerRoot (n : ℕ) (L E F : ℝ) := L*(chiral n E-chiral n F)

variable {n : ℕ} {L E F p r : ℝ}

theorem separated (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    |innerRoot n L E F| < outer n L E F := by
  have a : 0 < chiral n E := by unfold chiral; positivity
  have b : 0 < chiral n F := by unfold chiral; positivity
  rw [innerRoot,outer,abs_mul,abs_of_pos hL]
  apply mul_lt_mul_of_pos_left _ hL
  rw [abs_lt]
  constructor <;> linarith

theorem roots (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    BTZQuotient.Radii L 1 (massDatum n E F/8) (fluxDatum n L E F/4)
      (outer n L E F) (innerRoot n L E F) := by
  have a : (chiral n E)^2 = 12*E/n := sq_sqrt (by positivity)
  have b : (chiral n F)^2 = 12*F/n := sq_sqrt (by positivity)
  refine ⟨(separated hn hL hE hF).le,?_,?_⟩
  · unfold outer innerRoot massDatum
    linear_combination 2*L^2*a + 2*L^2*b
  unfold outer innerRoot fluxDatum
  linear_combination L^2*a - L^2*b

theorem data_eq (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    parameter L (outer n L E F) (innerRoot n L E F) = massDatum n E F ∧
      momentum L (outer n L E F) (innerRoot n L E F) = fluxDatum n L E F := by
  obtain ⟨a,b⟩ := parameters (roots hn hL hE hF) hL
  rw [a,b]
  constructor <;> ring

theorem horizon (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    Escapes L (massDatum n E F) (fluxDatum n L E F) r ↔ outer n L E F < r := by
  have a := escape_iff (roots hn hL hE hF) hL one_pos (r := r)
  rwa [show 8*1*(massDatum n E F/8) = massDatum n E F by ring,
    show 4*1*(fluxDatum n L E F/4) = fluxDatum n L E F by ring] at a

theorem unique_boundary (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    (∀ r, Escapes L (massDatum n E F) (fluxDatum n L E F) r ↔ p < r) ↔
    p = outer n L E F := by
  simp_rw [horizon hn hL hE hF]
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun d => lt_irrefl _ ((h p).mp d))
      (le_of_not_gt fun d => lt_irrefl _ ((h _).mpr d))
  rintro rfl _
  rfl

theorem signs (n : ℕ) (L E F : ℝ) :
    outer n L F E = outer n L E F ∧ innerRoot n L F E = -innerRoot n L E F ∧
    massDatum n F E = massDatum n E F ∧ fluxDatum n L F E = -fluxDatum n L E F := by
  unfold outer innerRoot massDatum fluxDatum
  refine ⟨?_,?_,?_,?_⟩ <;> ring

end
end Theory.ThermalSphere
