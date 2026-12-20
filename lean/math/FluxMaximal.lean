import math.FluxDiscrepancy

/-!
# A magnified test at the maximal charge

At k=N-d with d fixed, both limiting amplitudes vanish. At the
natural scale N^q for the squared far-field amplitude their limits
are respectively a rising factorial and an ordinary power.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Filter Topology Droplet

def nearMax (d N : ℕ) := N-d

theorem near_limit (d : ℕ) :
    Tendsto (fun N => (nearMax d N:ℝ)/N) atTop (𝓝 1) := by
  have t : Tendsto (fun N : ℕ => (d:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := t.const_sub 1
  rw [sub_zero] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop d,eventually_gt_atTop 0] with N b hn
  rw [nearMax,Nat.cast_sub b,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]

theorem near_exists (d : ℕ) : ∀ᶠ N in atTop, Flux.Circular (Flux.cell N)
    ((nearMax d N:ℝ)/N) (Flux.giant N (nearMax d N)) :=
  Flux.admissible (.of_forall fun _ => Nat.sub_le _ _) (near_limit d) ⟨one_pos,le_rfl⟩

variable {q : ℕ}

theorem step_scale (d : ℕ) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^q * numerator N (nearMax d N) q)
      atTop (𝓝 ((d+1).ascFactorial q:ℝ)) := by
  have a := ((Flux.shape_limit u).pow 2).mul_const ((d+1).ascFactorial q:ℝ)
  rw [one_pow,one_mul] at a
  apply a.congr'
  filter_upwards [eventually_ge_atTop d,eventually_gt_atTop 0] with N b hn
  rw [numerator,nearMax,scaled_eq hn (Nat.sub_le _ _),Nat.sub_sub_self b]
  field_simp

theorem matrix_near_limit (d : ℕ) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^q * ‖extremal N (nearMax d N) q‖^2)
      atTop (𝓝 (((d+1).ascFactorial q:ℝ)/q)) := by
  have g := Comparison.growing_charge (near_limit d) one_pos
  have b := all_orders (.of_forall fun _ => Nat.sub_le _ _) g one_pos (near_limit d) u q
  have t := b.add ((step_scale d u).div (series_limit u) (by positivity))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with N
  simp only [Pi.div_apply,tracePower,nearMax]
  ring

theorem hole_near_limit (d : ℕ) (u : 2 ≤ q) {D : ℕ → ℂ → ℝ}
    (b : ∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((nearMax d N:ℝ)/N) (D N)) :
    Tendsto (fun N : ℕ => (N:ℝ)^q * ‖Flux.far (D N) N q‖^2) atTop (𝓝 ((d:ℝ)^q/q)) := by
  have t := ((Flux.shape_limit u).pow 2).mul_const ((d:ℝ)^q/q)
  rw [one_pow,one_mul] at t
  apply t.congr'
  filter_upwards [b,eventually_ge_atTop d,eventually_gt_atTop 0] with N w h hn
  rw [Flux.far_power hn (by omega) w,Flux.circularPower,nearMax,Nat.cast_sub h,
    sub_div,div_self (by positivity : (N:ℝ) ≠ 0),sub_sub_cancel,div_pow]
  field_simp

theorem maximal_classical {N : ℕ} (n : 0 < N) (u : 2 ≤ q) :
    Flux.far (Flux.giant N N) N q = 0 := by
  rw [Flux.giant,Flux.far_hole n (by omega),Flux.position,
    div_self (by positivity : (N:ℝ) ≠ 0),Flux.anchor]
  simp [zero_pow (by omega : q ≠ 0)]

end
end Theory.Giant.Sea.FiniteRank
