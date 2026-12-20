import math.BMNFullDensity
import Mathlib.Analysis.PSeries

/-!
# A uniform summable tail on the triangular array of modes
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Finset Filter Topology Real
variable {f : ℕ → ℕ → ℝ}

theorem vanishing_average (K : ℕ)
    (point : ∀ i, ∃ a : ℝ, Tendsto (fun J => f J i) atTop (𝓝 a))
    {u : ℕ → ℝ} (hs : Summable u) (hp : ∀ i, 0 ≤ u i)
    (tail : ∀ᶠ J : ℕ in atTop, ∀ i, K ≤ i → 2*i ≤ J → |f J i| ≤ u i) :
    Tendsto (fun J : ℕ => spacing J * ∑ i : Index J, f J i.val) atTop (𝓝 0) := by
  choose a ha using point
  have l : Tendsto (fun J => ∑ i ∈ range K, |f J i|) atTop (𝓝 (∑ i ∈ range K, |a i|)) :=
    tendsto_finsetSum _ (fun i _ => (ha i).abs)
  have v := spacing_zero.mul (l.add_const (∑' i, u i))
  rw [zero_mul] at v
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [tail,eventually_ge_atTop (2*K)] with J hj hk
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (spacing_pos J),Fin.sum_univ_eq_sum_range]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (spacing_pos J).le
  have b : K ≤ J/2+1 := by omega
  rw [← sum_range_add_sum_Ico _ b]
  apply add_le_add_right
  refine le_trans ?_ (hs.sum_le_tsum (Ico K (J/2+1)) fun i _ => hp i)
  apply sum_le_sum
  intro i hi
  rw [mem_Ico] at hi
  exact hj i hi.1 (by omega)

theorem weight_limit :
    Tendsto (fun J : ℕ => spacing J * (4 * ∑ i : Index J, cos (angle J i.val)^2))
      atTop (𝓝 1) := by
  have a := spacing_scaled.add (spacing_zero.mul_const 3)
  rw [zero_mul,add_zero] at a
  apply a.congr'
  filter_upwards [eventually_ge_atTop 2] with J hJ
  simp only [cosine_sum hJ]
  ring

end
end Theory.PlaneWave.FullTrace
