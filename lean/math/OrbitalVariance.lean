import math.OrbitalWindow

/-!
# The first two centered moments of an occupied orbital

In oscillator units the squared distance has mean m+1 and
variance m+1. Keep the Gaussian mass explicit.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MeasureTheory

def radiusMean (m : ℕ) := (m:ℝ)+1

theorem radiusMean_pos (m : ℕ) : 0 < radiusMean m := by unfold radiusMean; positivity

theorem weightAt_step (m : ℕ) (z : ℂ) :
    weightAt (m+1) z = ‖z‖^2 * weightAt m z := by
  rw [weightAt,weightAt,mul_add,mul_one,pow_add]
  ring

theorem massAt_step (m : ℕ) : massAt (m+1) = radiusMean m * massAt m := by
  rw [massAt,massAt,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,radiusMean]
  ring

theorem radial_first (m : ℕ) :
    Integrable (fun z => (‖z‖^2-radiusMean m) * weightAt m z) ∧
    (∫ z, (‖z‖^2-radiusMean m) * weightAt m z) = 0 := by
  have e (z : ℂ) : (‖z‖^2-radiusMean m) * weightAt m z =
      weightAt (m+1) z - radiusMean m * weightAt m z := by
    rw [sub_mul,weightAt_step]
  simp only [e]
  have a := weightAt_integrable (m+1)
  have b := (weightAt_integrable m).const_mul (radiusMean m)
  refine ⟨a.sub b,?_⟩
  rw [integral_sub a b,integral_const_mul,weightAt_total,weightAt_total,massAt_step,sub_self]

theorem radial_second (m : ℕ) :
    Integrable (fun z => (‖z‖^2-radiusMean m)^2 * weightAt m z) ∧
    (∫ z, (‖z‖^2-radiusMean m)^2 * weightAt m z) = radiusMean m * massAt m := by
  have e (z : ℂ) : (‖z‖^2-radiusMean m)^2 * weightAt m z =
      weightAt (m+2) z - (2*radiusMean m) * weightAt (m+1) z +
        radiusMean m ^ 2 * weightAt m z := by
    rw [weightAt_step (m+1),weightAt_step m]
    ring
  simp only [e]
  have a := weightAt_integrable (m+2)
  have b := (weightAt_integrable (m+1)).const_mul (2*radiusMean m)
  have c := (weightAt_integrable m).const_mul (radiusMean m ^ 2)
  refine ⟨(a.sub b).add c,?_⟩
  have t : Integrable (fun z => weightAt (m+2) z - (2*radiusMean m) * weightAt (m+1) z) :=
    a.sub b
  rw [integral_add t c,integral_sub a b,integral_const_mul,integral_const_mul,
    weightAt_total,weightAt_total,weightAt_total,massAt_step (m+1),massAt_step m,
    radiusMean,radiusMean,Nat.cast_succ]
  ring

end
end Theory.Husimi
