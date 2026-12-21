import math.EnergyBoundary

/-!
# The angular coefficient at short distances

An explicit primitive of the dimensionless spatial integral fixes
the factor in the asymptotic mass reading.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real

def angular (x : ℝ) := x^4/(1+x^2)^4
def arc (x : ℝ) := arctan x/16 + (-3*x-8*x^3+3*x^5)/(48*(1+x^2)^3)

theorem arc_diff (x : ℝ) : HasDerivAt arc (angular x) x := by
  have q : 0 < 1+x^2 := by positivity
  have i := hasDerivAt_id' x
  have n := ((i.const_mul (-3)).sub ((i.pow 3).const_mul 8)).add ((i.pow 5).const_mul 3)
  have d := (((i.pow 2).const_add 1).pow 3).const_mul 48
  refine (((Real.hasDerivAt_arctan x).div_const 16).add (n.div d
    (by dsimp; positivity))).congr_deriv ?_
  norm_num [angular]
  field_simp
  ring

theorem arc_power {k : ℕ} (h : k < 6) :
    Tendsto (fun x : ℝ => x^k*(1/(1+x^2)^3)) atTop (𝓝 0) := by
  refine tail_zero (B:=1) (f:=fun x => 1/(1+x^2)^3) h (fun x _ => by positivity) ?_
  intro x
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul,show x^6 = (x^2)^3 by ring]
  exact pow_le_pow_left₀ (sq_nonneg x) (le_add_of_nonneg_left zero_le_one) _

theorem arc_limit : Tendsto arc atTop (𝓝 (π/32)) := by
  have a := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 16
  have w := a.add (((((arc_power (k:=1) (by decide)).const_mul (-3)).sub
    ((arc_power (k:=3) (by decide)).const_mul 8)).add
    ((arc_power (k:=5) (by decide)).const_mul 3)).div_const 48)
  convert w using 1
  · ext x
    unfold arc
    field_simp
  congr 1
  ring

theorem angular_integral : (∫ x in Ioi (0:ℝ), angular x) = π/32 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x (_ : x ∈ Ici (0:ℝ)) => arc_diff x)
    (fun _ _ => by unfold angular; positivity) arc_limit
  simpa [arc] using h

end
end Theory.RadialEnergy
