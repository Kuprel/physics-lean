import math.D3LightBounds
import math.D3Alignment

/-!
# Scaling of a fixed trace and a moving column

Apply the same rising-factorial limit to both bounds on the trace
norm and to the ladder element between the two column states.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {k : ℕ → ℕ} {a : ℝ} {q : ℕ}

theorem scaled_ladder (h : ∀ᶠ N in atTop, k N ≤ N)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N => ((N-k N+1).ascFactorial q:ℝ) / (N:ℝ)^q)
      atTop (𝓝 ((1-a)^q)) := by
  induction q with
  | zero => simp
  | succ r ih =>
    have t : Tendsto (fun N : ℕ => (1+(r:ℝ))/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have v := ih.mul (((tendsto_const_nhds (x := (1:ℝ))).sub e).add t)
    rw [add_zero,← pow_succ] at v
    apply v.congr'
    filter_upwards [h,eventually_gt_atTop 0] with N hn nv
    rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hn,pow_succ]
    field_simp
    ring

theorem light_limit (d : 2 ≤ q) :
    Tendsto (fun N => lightWeight N q / (N:ℝ)^q) atTop (𝓝 (q:ℝ)) := by
  have s (r : ℕ) :
      Tendsto (fun N : ℕ => (q:ℝ) * ((N-r+1).ascFactorial q:ℝ) / (N:ℝ)^q)
        atTop (𝓝 (q:ℝ)) := by
    have v : Tendsto (fun N : ℕ => (r:ℝ)/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero,one_pow,mul_one,mul_div_assoc] using
      (scaled_ladder (k := fun _ => r) (eventually_ge_atTop r) v q).const_mul (q:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (s q) (s 0) ?_ ?_
  · filter_upwards [eventually_ge_atTop q] with N hn
    rw [← Nat.add_descFactorial_eq_ascFactorial,Nat.sub_add_cancel hn]
    exact div_le_div_of_nonneg_right (light_bounds d hn).1 (by positivity)
  filter_upwards [eventually_ge_atTop q] with N hn
  exact div_le_div_of_nonneg_right (light_bounds d hn).2 (by positivity)

theorem lower_charge (g : Tendsto k atTop atTop) (q : ℕ) :
    Tendsto (fun N => k N-q) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  exact (g.eventually (eventually_ge_atTop (m+q))).mono fun _ h => by omega

theorem lower_density (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N => ((k N-q:ℕ):ℝ)/N) atTop (𝓝 a) := by
  have s : Tendsto (fun N : ℕ => (q:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := e.sub s
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [g.eventually (eventually_ge_atTop q)] with N hn
  rw [Nat.cast_sub hn,sub_div]

theorem relative_weight (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N => retained N (k N-q) / retained N (k N)) atTop (𝓝 1) := by
  have v := growing (k := fun N => k N-q) (h.mono fun _ u => by omega)
    (lower_charge g q) (lower_density g e q)
  have r := v.div (growing h g e) (Real.exp_pos _).ne'
  rw [div_self (Real.exp_pos _).ne'] at r
  exact r

end
end Theory.Giant.Sea
