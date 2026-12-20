import math.DropletCellRate

/-!
# A charge-independent change of vacuum scale cannot close the gap

For two distinct limiting charge fractions the fractional changes
needed in the same harmonic have different exponential rates. This
obstructs even an arbitrary rank-dependent rescaling of the power.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Flux.Position Filter Topology Real

def requiredChange (N k q : ℕ) := powerError N k q / ‖Cell.reading N k q‖^2

variable {N k q : ℕ} {K L : ℕ → ℕ} {a b : ℝ}

theorem rate_falls (x : 0 ≤ a) (d : a < b) (y : b < 1) : rate b < rate a := by
  have hb := x.trans_lt d
  have t := mul_pos_of_neg_of_neg (sub_neg.mpr d) (log_neg hb y)
  unfold rate
  rcases x.eq_or_lt with z|z
  · subst a
    linarith
  have r := mul_le_mul_of_nonneg_right (self_sub_one_le_mul_log (div_nonneg x hb.le)) hb.le
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hb.ne',mul_right_comm,
    div_mul_cancel₀ _ hb.ne',log_div z.ne' hb.ne'] at r
  linarith

theorem reading_positive (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    0 < ‖Cell.reading N k q‖^2 := by
  have n : 0 < N := by omega
  rw [cell_split h d u]
  exact mul_pos (trace_power_pos h d u) (div_pos (share_pos n _) (share_pos n _))

theorem required_leading (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N => requiredChange N (K N) q / boundaryWeight N (K N) q)
      atTop (𝓝 (Flux.Position.factor (1-a) q)) := by
  have d := deficit_limit h e
  have b₀ := sub_nonneg.mpr p.2
  have b₁ := sub_lt_self 1 p.1
  have t := ((boundary_dominates h p e u).mul (Flux.Position.share_limit b₀ b₁ d)).div
    (Flux.Position.share_limit b₀ b₁ (shift_density d q)) one_ne_zero
  rw [div_one,mul_one] at t
  apply t.congr'
  filter_upwards [h,(Comparison.growing_charge e p.1).eventually (eventually_ge_atTop q)]
    with N hn w
  simp only [Pi.div_apply,requiredChange,relativeError,cell_split hn w u,div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem required_rate (h : ∀ᶠ N in atTop, K N ≤ N) (p : a ∈ Set.Ioc (0:ℝ) 1)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) :
    Tendsto (fun N => log (requiredChange N (K N) q)/N) atTop (𝓝 (-rate (1-a))) := by
  have z := Flux.Position.factor_pos (sub_nonneg.mpr p.2) (show 0 < q by omega)
  have r := required_leading h p e u
  have t := ((r.log z.ne').div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
    (boundary_rate h p.1 e (by omega : 0 < q))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0,r.eventually (lt_mem_nhds z)] with N n v
  have w : 0 < boundaryWeight N (K N) q := poisson_pos n _
  rw [log_div ((div_pos_iff_of_pos_right w).mp v).ne' w.ne']
  ring

theorem change_of_match {c : ℝ} (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q)
    (m : c * ‖Cell.reading N k q‖^2 = ‖extremal N k q‖^2) :
    requiredChange N k q = c-1 := by
  rw [requiredChange,powerError,← m,div_eq_iff (reading_positive h d u).ne']
  ring

theorem no_common_gain (h : ∀ᶠ N in atTop, K N ≤ N) (g : ∀ᶠ N in atTop, L N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (f : Tendsto (fun N => (L N:ℝ)/N) atTop (𝓝 b))
    (p : 0 < a) (d : a < b) (t : b ≤ 1) (u : 2 ≤ q) :
    ∀ᶠ N in atTop, ¬ ∃ c : ℝ,
      c * ‖Cell.reading N (K N) q‖^2 = ‖extremal N (K N) q‖^2 ∧
      c * ‖Cell.reading N (L N) q‖^2 = ‖extremal N (L N) q‖^2 := by
  have i := required_rate h ⟨p,d.le.trans t⟩ e u
  have j := required_rate g ⟨p.trans d,t⟩ f u
  have r := rate_falls (sub_nonneg.mpr t) (sub_lt_sub_left d 1) (sub_lt_self _ p)
  filter_upwards [h,g,(Comparison.growing_charge e p).eventually (eventually_ge_atTop q),
    (Comparison.growing_charge f (p.trans d)).eventually (eventually_ge_atTop q),
    j.eventually_lt i (neg_lt_neg r)] with N hn gn v w lt
  rintro ⟨c,x,y⟩
  rw [change_of_match hn v u x,change_of_match gn w u y] at lt
  exact lt_irrefl _ lt

end
end Theory.Giant.Sea.FiniteRank
