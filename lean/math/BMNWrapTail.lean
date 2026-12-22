import math.BMNWrapBounds

/-!
# Certified bounds for any nonempty cutoff on virtual charges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter Topology Finset

def estimate (b : ℝ → ℝ) (n : ℕ) :=
  (∑ m ∈ range n, contribution m) - b n

theorem bounds_limit :
    Tendsto shortBound atTop (𝓝 0) ∧ Tendsto longBound atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x*(x+1)) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro x; change x ≤ _; nlinarith [sq_nonneg x]) tendsto_id
  have u := t.inv_tendsto_atTop
  have a : Tendsto shortBound atTop (𝓝 0) := by
    have s := ((((u.pow 4).const_mul 252).sub ((u.pow 5).const_mul (5392/5))).add
      ((u.pow 6).const_mul (10672/3))).sub ((u.pow 7).const_mul (12864176/945))
    norm_num at s
    apply s.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold shortBound
    field_simp
  refine ⟨a,?_⟩
  have k := a.add ((u.pow 8).const_mul (27820712/405))
  norm_num at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold longBound
  field_simp

theorem width (n : ℕ) :
    estimate shortBound n - estimate longBound n =
      27820712/(405*((n:ℝ)*(n+1))^8) := by
  unfold estimate longBound
  ring

end
end Theory.PlaneWave.Wrapping
