import math.RadialShellMassless
import math.RadialShellRecursion
import math.RadialShellDerivative
import math.WilsonEnvelope

/-!
# Radial data of a single mass

A single shell solves the radial equations with constant local mass.
This gives exact comparison functions including at zero mass.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

open WilsonInvariant

def force (m t : ℝ) := t/7 * kernel 3 t m

theorem particle_diff (p : 0 < t) (h : 0 ≤ m) :
    HasDerivAt (fun s => kernel 2 s m) (-force m t) t := by
  refine (kernel_diff 2 p h).congr_deriv ?_
  norm_num [force]
  ring

theorem force_diff (p : 0 < t) (h : 0 ≤ m) :
    HasDerivAt (force m) (-(m^2*kernel 2 t m + 7/t*force m t)) t := by
  refine (((hasDerivAt_id' t).div_const 7).mul (kernel_diff 3 p h)).congr_deriv ?_
  have a := recursion 2 p h
  norm_num [force] at a ⊢
  field_simp
  linarith

def particle (m : ℝ) (h : 0 ≤ m) : Data where
  Y t := kernel 2 t m
  X := force m
  L t := m^2 * kernel 2 t m
  B t := m^2 * force m t
  Z t := m^4 * kernel 2 t m
  pos _ p := kernel_pos 2 p h
  down _ p := mul_nonneg (by positivity) (kernel_nonneg _ _ _)
  subharmonic _ _ := mul_nonneg (sq_nonneg m) (kernel_nonneg _ _ _)
  gram _ _ := le_of_eq (by ring)
  dy _ p := particle_diff p h
  dx _ p := force_diff p h
  dl _ p := ((particle_diff p h).const_mul (m^2)).congr_deriv (by ring)
  db _ p := ((force_diff p h).const_mul (m^2)).congr_deriv (by ring)

theorem particle_mass (p : 0 < t) (h : 0 ≤ m) : (particle m h).localMass t = m := by
  have v := (particle m h).mass_eq p
  exact (sq_eq_sq₀ ((particle m h).mass_nonneg t) h).mp
    (mul_right_cancel₀ ((particle m h).pos _ p).ne' v)

end
end Theory.RadialShell
