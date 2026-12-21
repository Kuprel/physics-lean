import math.EnergyPower

/-!
# Vanishing boundary terms for the Gaussian radial identity

Even when the mass threshold is zero all the required terms
vanish at large separation. No boundary regularity at zero time
is used here.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

theorem tail_zero {f : ℝ → ℝ} {k n : ℕ} {B : ℝ} (p : k < n)
    (q : ∀ r : ℝ, 0 < r → 0 ≤ f r) (u : ∀ r : ℝ, r^n*f r ≤ B) :
    Tendsto (fun r : ℝ => r^k*f r) atTop (𝓝 0) := by
  have z : n-k ≠ 0 := by omega
  have j := tendsto_const_nhds (x:=B) |>.div_atTop (tendsto_pow_atTop (α:=ℝ) z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r b using mul_nonneg (by positivity) (q r b)
  filter_upwards [eventually_gt_atTop 0] with r b
  rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add,Nat.add_sub_of_le p.le]
  exact u r

theorem mass_zero (d : Sixth A) (p : 0 < t) : Tendsto (A.mass t) atTop (𝓝 0) :=
  tail_zero (k:=5) (n:=6) (by decide) (fun r _ => (field_pos A p r).le) (y_bound d p)

theorem flux_zero (d : Sixth A) (p : 0 < t) : Tendsto (A.flux t) atTop (𝓝 0) := by
  have y := tail_zero (k:=3) (n:=6) (by decide) (fun r _ => (field_pos A p r).le) (y_bound d p)
  have x := tail_zero (k:=5) (n:=8) (by decide) (fun r _ => slope_nonneg A p r) (x_bound A p)
  have u := (y.const_mul 5).sub x
  rw [mul_zero,sub_zero] at u
  apply u.congr
  intro r
  simp only [Data.flux,Data.first,slopeAt]
  ring

def bracket (A : Data) (a t r : ℝ) :=
  exp (-a*r^2)*(A.flux t r + 2*a*A.mass t r)

theorem bracket_zero (d : Sixth A) (p : 0 < t) (q : 0 < a) :
    Tendsto (bracket A a t) atTop (𝓝 0) := by
  have j := (flux_zero d p).add ((mass_zero d p).const_mul (2*a))
  rw [mul_zero,add_zero] at j
  have k := tendsto_exp_atBot.comp ((tendsto_pow_atTop (α:=ℝ)
    (by decide : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr q))
  have v := k.mul j
  rw [zero_mul] at v
  exact v

end
end Theory.RadialEnergy
