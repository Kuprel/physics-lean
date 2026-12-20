import math.FluxCutoff
import math.PolarDisk

/-!
# The boundary term omitted by conditioning the hole position

Raising the radial power by one changes the normalized mass by
exactly a Poisson probability. Its parameter is the squared
nesting radius in the holomorphic coordinate.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Husimi Real

def radius (N : ℕ) := cutoff N ^ 2

def poisson (N j : ℕ) := exp (-radius N) * radius N ^ j / j.factorial

variable {N : ℕ}

theorem radius_pos (n : 0 < N) : 0 < radius N := pow_pos (cutoff_pos n) _

theorem poisson_pos (n : 0 < N) (m : ℕ) : 0 < poisson N m := by
  have := radius_pos n
  unfold poisson
  positivity

theorem boundary (n : 0 < N) (m : ℕ) :
    ((m:ℝ)+1) * mass N m - mass N (m+1) =
      Real.pi * (radius N ^ (m+1) * exp (-radius N)) := by
  let g (u : ℝ) := u^(m+1) * exp (-u)
  let f (u : ℝ) := ((m:ℝ)+1) * (u^m * exp (-u)) - g u
  have h (u : ℝ) (_ : 0 ≤ u) : HasDerivAt g (f u) u := by
    apply ((((hasDerivAt_id' u).pow (m+1)).mul
      (hasDerivAt_id' u).neg.exp)).congr_deriv
    simp [f,g]
    ring
  have c : Continuous f := by unfold f g; fun_prop
  have eq (z : ℂ) :
      ((m:ℝ)+1) * weightAt m z - weightAt (m+1) z = f (‖z‖^2) := by
    simp only [f,g,weightAt,PlaneGaussian.gaussian,pow_mul]
  rw [mass,mass,← integral_const_mul,← integral_sub
    ((weightAt_integrable _).const_mul _).integrableOn (weightAt_integrable _).integrableOn,
    domain]
  simp_rw [eq]
  rw [disk_integral c h (cutoff_pos n).le,show g 0 = 0 by simp [g],sub_zero]
  rfl

theorem share_drop (n : 0 < N) (m : ℕ) :
    share N m - share N (m+1) = poisson N (m+1) := by
  rw [share,share,poisson,massAt,massAt,Nat.factorial_succ]
  push_cast
  have := Real.pi_pos
  field_simp
  linear_combination boundary n m

theorem poisson_step (n : 0 < N) (m : ℕ) :
    poisson N m = ((m:ℝ)+1) / radius N * poisson N (m+1) := by
  have := radius_pos n
  rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

end
end Theory.Droplet.Flux.Position
