import math.FluxQuantized
import math.FluxConditioning
import math.FluxConcentration
import math.FluxMaximal

/-!
# Independent prediction from the quantized hole

Compare normalized integrals on the physical disk with the projected
matrix result. The entire first-order discrepancy of a classical hole
disappears. The next discrepancy survives quantization of translations.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Flux.Position Filter Topology

variable {N k q : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem nested_split (hk : k ≤ N) (hd : q ≤ k) (u : 2 ≤ q) :
    ‖quantized N k q‖^2 = stepPower N k q * (Flux.Position.share N (N-k+q) / Flux.Position.share N (N-k)) := by
  have hn : 0 < N := by omega
  rw [quantized_power hn hk hd (by omega),stepPower,numerator,scaled_eq hn hk]

theorem nested_bound (hk : k ≤ N) (hd : q ≤ k) (u : 2 ≤ q) :
    ‖quantized N k q‖^2 ≤ stepPower N k q := by
  have hn : 0 < N := by omega
  rw [nested_split hk hd u]
  apply mul_le_of_le_one_right _ ((div_le_one (share_pos hn _)).mpr (share_anti hn _ _))
  rw [stepPower,numerator,scaled_eq hn hk]
  positivity

theorem deficit_limit (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun N => ((N-K N:ℕ):ℝ)/N) atTop (𝓝 (1-a)) := by
  apply (e.const_sub 1).congr'
  filter_upwards [h,eventually_gt_atTop 0] with N b hn
  rw [Nat.cast_sub b,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]

theorem nested_rate (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) (r : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (‖quantized N (K N) q‖^2 - stepPower N (K N) q))
      atTop (𝓝 0) := by
  have t := ((numerator_limit e u).div_const (q:ℝ)).mul
    (ratio_rate (sub_nonneg.mpr p.2) (sub_lt_self _ p.1) (deficit_limit h e) q r)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [h,(Comparison.growing_charge e p.1).eventually (eventually_ge_atTop q)]
    with N hn hd
  rw [nested_split hn hd u,stepPower]
  ring

theorem nested_first (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ) * (‖extremal N (K N) q‖^2 - ‖quantized N (K N) q‖^2))
      atTop (𝓝 0) := by
  have t := (step_first h p.1 e u).sub (nested_rate h p e u 1)
  simpa only [pow_one,sub_zero,← mul_sub,sub_sub_sub_cancel_right] using t

theorem nested_second (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (‖extremal N (K N) q‖^2 - ‖quantized N (K N) q‖^2))
      atTop (𝓝 (secondTerm q a)) := by
  have t := (step_second h p.1 e u).sub (nested_rate h p e u 2)
  simpa only [sub_zero,← mul_sub,sub_sub_sub_cancel_right] using t

theorem nested_near (d : ℕ) (u : 2 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^q * ‖quantized N (nearMax d N) q‖^2)
      atTop (𝓝 (((d+1).ascFactorial q:ℝ)/q)) := by
  have t := (nested_rate (.of_forall fun _ => Nat.sub_le _ _) ⟨one_pos,le_rfl⟩ (near_limit d) u q).add
    ((step_scale d u).div_const (q:ℝ))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with N
  simp only [stepPower,nearMax]
  ring

end
end Theory.Giant.Sea.FiniteRank
