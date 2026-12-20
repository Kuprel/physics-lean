import math.ThermalCopies
import math.AdSVacuumEnergy
import math.BTZEscape

/-!
# Calibrating the scale and locating the escape radius

The charge dictionary identifies the physical time generator with
the sum of the two cylinder energies divided by L. The angular
generator is their difference. Matching their vacuum to the AdS
hyperboloid fixes G before we count any excited states.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real AdSVacuumEnergy
open BTZQuotient (Escapes Radii)

def mass (L E F : ℝ) := (E+F)/L
def angular (E F : ℝ) := E-F
def newton (n : ℕ) (L : ℝ) := 3*L/n

def vacuumMatch (n : ℕ) (L G : ℝ) :=
  let E := plus n (empty n)
  let F := minus n (empty n)
  ∀ a c : ℝ, BTZ.normSq L G (mass L E F) (angular E F) 1 ![a,0,c] =
    norm22 (tangent L 0 1 0 a 0 c)

variable {n : ℕ} {L G E F : ℝ}

theorem newton_pos (hn : 0 < n) (hL : 0 < L) : 0 < newton n L :=
  div_pos (by positivity) (by exact_mod_cast hn)

theorem calibration (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) :
    vacuumMatch n L G ↔ G = newton n L := by
  have u : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold vacuumMatch
  rw [(zero_modes n).1,(zero_modes n).2,charges hL hG,mass,angular,sub_self,eq_self,and_true,newton]
  field_simp
  constructor <;> intro h <;> linarith

theorem calibrated (hn : 0 < n) (hL : 0 < L) :
    vacuumMatch n L (newton n L) :=
  (calibration hn hL (newton_pos hn hL)).mpr rfl

theorem central (hn : 0 < n) (hL : 0 < L) :
    Holography.brownHenneaux L (newton n L) = n/2 := by
  have u : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Holography.brownHenneaux,newton]
  field_simp

def outer (L G E F : ℝ) := BTZQuotient.plus L G (mass L E F) (angular E F)
def innerRadius (L G E F : ℝ) := BTZQuotient.minus L G (mass L E F) (angular E F)

theorem bound (hL : 0 < L) (he : 0 < E) (hf : 0 < F) :
    |angular E F| < mass L E F * L := by
  rw [mass,div_mul_cancel₀ _ hL.ne',angular,abs_lt]
  constructor <;> linarith

theorem radii (hL : 0 < L) (hG : 0 < G) (he : 0 < E) (hf : 0 < F) :
    Radii L G (mass L E F) (angular E F) (outer L G E F) (innerRadius L G E F) :=
  BTZQuotient.signed hL hG (bound hL he hf).le

theorem separated (hL : 0 < L) (hG : 0 < G) (he : 0 < E) (hf : 0 < F) :
    |innerRadius L G E F| < outer L G E F := by
  have r := radii hL hG he hf
  exact lt_of_le_of_ne r.order (mt (r.extreme hL hG).mp (bound hL he hf).ne)

theorem horizon (hL : 0 < L) (hG : 0 < G) (he : 0 < E) (hf : 0 < F) (r : ℝ) :
    Escapes L G (mass L E F) (angular E F) r ↔ outer L G E F < r :=
  (radii hL hG he hf).escape_iff hL hG

theorem unique_boundary (hL : 0 < L) (hG : 0 < G) (he : 0 < E) (hf : 0 < F) {p : ℝ} :
    (∀ r, Escapes L G (mass L E F) (angular E F) r ↔ p < r) ↔ p = outer L G E F := by
  simp_rw [horizon hL hG he hf]
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun d => lt_irrefl _ ((h p).mp d))
      (le_of_not_gt fun d => lt_irrefl _ ((h _).mpr d))
  rintro rfl _
  exact Iff.rfl

end
end Theory.ThermalCircle
