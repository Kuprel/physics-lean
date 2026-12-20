import math.FluxCutoff

/-!
# The sign of the nesting correction

Weighting a radial distribution by an increasing power can only
decrease the fraction lying inside the disk. This argument compares
the inside and outside moments at the same radius.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Husimi

theorem outside (N m : ℕ) :
    massAt m - mass N m = ∫ z in (domain N)ᶜ, weightAt m z := by
  rw [mass,← weightAt_total,← integral_add_compl
    (show MeasurableSet (domain N) from measurableSet_ball) (weightAt_integrable m),
    add_sub_cancel_left]

theorem raise (m q : ℕ) (z : ℂ) :
    weightAt (m+q) z = (‖z‖^2)^q * weightAt m z := by
  rw [weightAt,weightAt,mul_add,pow_add,← pow_mul]
  ring

theorem inside_bound (N m q : ℕ) :
    mass N (m+q) ≤ (cutoff N ^ 2)^q * mass N m := by
  rw [mass,mass,← integral_const_mul]
  apply setIntegral_mono_on (weightAt_integrable _).integrableOn
    ((weightAt_integrable _).const_mul _).integrableOn measurableSet_ball
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  rw [raise]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) q)
    (weightAt_nonneg m z)

theorem outside_bound {N : ℕ} (hn : 0 < N) (m q : ℕ) :
    (cutoff N ^ 2)^q * (massAt m - mass N m) ≤ massAt (m+q) - mass N (m+q) := by
  rw [outside,outside,← integral_const_mul]
  apply setIntegral_mono_on ((weightAt_integrable _).const_mul _).integrableOn
    (weightAt_integrable _).integrableOn measurableSet_ball.compl
  intro z hz
  rw [Set.mem_compl_iff,mem_ball,dist_zero_right,not_lt] at hz
  rw [raise]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (cutoff_pos hn).le hz 2) q)
    (weightAt_nonneg m z)

theorem share_anti {N : ℕ} (hn : 0 < N) (m q : ℕ) :
    share N (m+q) ≤ share N m := by
  rw [share,share,div_le_div_iff₀ (massAt_pos _) (massAt_pos _)]
  have x := mul_le_mul_of_nonneg_right (inside_bound N m q) (sub_nonneg.mpr (mass_bound N m))
  have y := mul_le_mul_of_nonneg_left (outside_bound hn m q) (mass_pos hn m).le
  linear_combination x + y

end
end Theory.Droplet.Flux.Position
