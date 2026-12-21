import checks.CheckGapMatrix
import math.ChargeTail

/-!
# Uniform decay of the derivative at real spacelike separations
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay WilsonTime Real
variable {a b d m R : ℝ} {w : Word T}

theorem speed_estimate (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (p : 0 < a) (k : a < m) (l : 0 ≤ R) (u : Inside T d w) (q : 0 < d)
    {n : ℕ} (t : R+6*d+4 ≤ n) {z : Spacetime} (j : (n:ℝ)+R+3+d ≤ room z) :
    normalization a R * ‖speed T (product T w) z‖ ≤
      2*π*(2*((2*(n:ℝ))^3 * cost T))*(2*size T (product T w) (reversed T w)) := by
  obtain ⟨i,g⟩ := inside_product u
  have k' : d+d ≤ room (-z) := by rw [room_neg]; linarith
  have y := mixed_shift h (product_pair h w) i g (-z) k'
  have r := charge_difference h P e p k l n _ _ (z := -Complex.I * speed T (product T w) z)
    (fun s hs => value h P (charge_acts h P q hs t) (charge_paired h P s n) u z
      (distant h (charge_local T n hs) i (by rwa [room_neg])))
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul] at r
  exact r.trans (mul_le_mul_of_nonneg_left y (by unfold cost; positivity))

theorem speed_decay (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (p : 0 < b) (k : b < m) (u : Inside T d w) (q : 0 < d) :
    ∀ᶠ R : ℝ in atTop, ∀ z, 2*R+7*d+8 ≤ room z →
      ‖speed T (product T w) z‖ ≤ exp (-b*R) := by
  obtain ⟨a,x,y⟩ := exists_between k
  let K := 2*π*(2*(4^3 * cost T))*(2*size T (product T w) (reversed T w))
  filter_upwards [decay x K,eventually_ge_atTop (6*d+5)] with R v l
  intro z j
  have r : 0 ≤ R := by linarith
  let n := ⌈R+6*d+4⌉₊
  have f : R+6*d+4 ≤ (n:ℝ) := Nat.le_ceil _
  have g : (n:ℝ) < R+6*d+4+1 := Nat.ceil_lt_add_one (by positivity)
  apply v _ (norm_nonneg _)
  refine (speed_estimate h P e (p.trans x) y r u q f (z := z) (by linarith)).trans ?_
  calc
    _ ≤ 2*π*(2*((4*R)^3 * cost T))*(2*size T (product T w) (reversed T w)) := by
      have i : 0 ≤ size T (product T w) (reversed T w) := sqrt_nonneg _
      have t : 0 ≤ cost T := norm_nonneg _
      have z₁ : 2*(n:ℝ) ≤ 4*R := by linarith
      have z₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) z₁ 3) t
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left z₂ (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
        (by positivity)
    _ = K*R^3 := by unfold K; ring

theorem speed_at (h : T.Reconstructed) (P : Phases T) (u : Inside T d w)
    (q : 0 < d) (z : Spacetime) (t : ℝ) :
    HasDerivAt (fun s => correlation T (product T w) (z+along s))
      (speed T (product T w) (z+along t)) t := by
  obtain ⟨n,f⟩ := exists_nat_ge (0+6*d+4)
  have k := correlation_derivative h P
    (charge_acts h P q (show |(0:ℝ)| ≤ 0 from (abs_zero).le) f)
    (charge_paired h P 0 n) u (z+along t)
  rw [speed,k.deriv]
  rw [hasDerivAt_iff_tendsto_slope_zero] at k ⊢
  simp only [zero_add,along_zero,add_zero] at k
  simp_rw [along_addition,← add_assoc]
  exact k

theorem time_decay (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (p : 0 < b) (k : b < m) (u : Inside T d w) (q : 0 < d) :
    ∀ᶠ R : ℝ in atTop, ∀ (z : Spacetime) (s : ℝ), 2*R+7*d+8+|s| ≤ room z →
      ‖correlation T (product T w) (z+along s) - correlation T (product T w) z‖ ≤
        exp (-b*R) * |s| := by
  filter_upwards [speed_decay h P e p k u q] with R t
  intro z s l
  have j (x : ℝ) (hx : x ∈ Metric.closedBall (0:ℝ) |s|) :
      ‖speed T (product T w) (z+along x)‖ ≤ exp (-b*R) := by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hx
    apply t
    have a : along x 0 = 0 := by simp [along,Fin.last]
    have y : time (along x) = x := by simp [time,along,timeAxis]
    refine le_trans ?_ (room_add z (along x))
    rw [a,y,abs_zero]
    linarith
  have v := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (speed_at h P u q z x).hasDerivWithinAt) j (convex_closedBall _ _)
    (Metric.mem_closedBall_self (abs_nonneg s)) (show s ∈ Metric.closedBall (0:ℝ) |s| by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs])
  rwa [along_zero,add_zero,sub_zero,Real.norm_eq_abs] at v

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.speed_estimate
#print axioms WilsonPublicCheck.Charge.speed_decay
#print axioms WilsonPublicCheck.Charge.speed_at
#print axioms WilsonPublicCheck.Charge.time_decay
