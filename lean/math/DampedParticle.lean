import math.RadialShellBrackets
import math.BernsteinTests

/-!
# Removing the first derivative in the energy equation

For a single mass the transformed equation has positive potential
m² + 35/(4t²). The massless comparison fixes the sign of the first
derivative even at m = 0.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell
variable {t m s : ℝ} {k n : ℕ}

def factor (t : ℝ) := t^3*√t
def wave (m t : ℝ) := factor t * kernel 2 t m
def flux (m t : ℝ) := factor t * (force m t - (7/(2*t))*kernel 2 t m)

theorem factor_diff (p : 0 < t) : HasDerivAt factor (7/(2*t)*factor t) t := by
  refine (((hasDerivAt_id' t).pow 3).mul (Real.hasDerivAt_sqrt p.ne')).congr_deriv ?_
  norm_num [factor]
  field_simp
  rw [sq_sqrt p.le]
  ring

theorem wave_diff (p : 0 < t) (q : 0 ≤ m) :
    HasDerivAt (wave m) (-flux m t) t := by
  refine ((factor_diff p).mul (particle_diff p q)).congr_deriv ?_
  rw [flux]
  ring

theorem flux_diff (p : 0 < t) (q : 0 ≤ m) :
    HasDerivAt (flux m) (-(m^2*wave m t + 35/4 * (wave m t/t^2))) t := by
  have e := (hasDerivAt_const t (7:ℝ)).div ((hasDerivAt_id' t).const_mul 2) (by positivity)
  refine ((factor_diff p).mul ((force_diff p q).sub
    (e.mul (particle_diff p q)))).congr_deriv ?_
  simp only [wave,Pi.div_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

theorem wave_pos (p : 0 < t) (q : 0 ≤ m) : 0 < wave m t :=
  mul_pos (by unfold factor; positivity) (kernel_pos _ p q)

theorem zero_slope (p : 0 < t) : force 0 t/kernel 2 t 0 = 6/t := by
  rw [force,massless 3 p,massless 2 p]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem force_bound (p : 0 < t) (q : 0 ≤ m) :
    6/t ≤ force m t/kernel 2 t m := by
  rw [← zero_slope p]
  exact compare_slopes (A:=particle m q) (B:=particle 0 le_rfl) p (kernel_limit _ q)
    (fun _ v => lower_mass le_rfl (particle m q).rate_nonneg (p.trans_le v))

theorem flux_pos (p : 0 < t) (q : 0 ≤ m) : 0 < flux m t := by
  apply mul_pos (by unfold factor; positivity)
  apply sub_pos.mpr
  rw [← lt_div_iff₀ (kernel_pos 2 p q)]
  refine lt_of_lt_of_le ?_ (force_bound p q)
  field_simp
  norm_num

end
end Theory.DampedRadial
