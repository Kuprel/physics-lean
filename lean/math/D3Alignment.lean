import math.D3TraceShare
import math.D3Scaling

/-!
# Macroscopic alignment

Let k grow without bound with k/N tending to a. The squared
overlap of the two normalized traceless states tends to a exp(1−a).
Off the common range, assign zero for the purpose of taking limits.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

def alignment (N k : ℕ) :=
  if h : 0 < N ∧ k ≤ N then
    let : NeZero N := ⟨h.1.ne'⟩
    overlap N k h.2
  else 0

theorem alignment_eq {N k : ℕ} (d : 1 < k) (h : k ≤ N) :
    alignment N k = share N k / retained N k := by
  let : NeZero N := ⟨by omega⟩
  rw [alignment,dite_eq_left (show 0 < N ∧ k ≤ N from ⟨by omega,h⟩)]
  exact split_overlap d h

variable {k : ℕ → ℕ} {a : ℝ}

theorem share_limit (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun N => share N (k N)) atTop (𝓝 a) := by
  have u : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have low : Tendsto (fun N => ((k N:ℝ)-1)/N) atTop (𝓝 a) := by
    simpa only [sub_div,sub_zero] using e.sub u
  have high := low.add (u.comp g)
  rw [add_zero] at high
  have b := (g.eventually (eventually_gt_atTop 1)).and h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (b.mono fun _ t => (share_bounds t.1 t.2).1) (b.mono fun _ t => (share_bounds t.1 t.2).2)

theorem macroscopic (h : ∀ᶠ N in atTop, k N ≤ N) (g : Tendsto k atTop atTop)
    (e : Tendsto (fun N => (k N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun N => alignment N (k N)) atTop (𝓝 (a * Real.exp (1-a))) := by
  have v := (share_limit h g e).div (growing h g e) (Real.exp_pos _).ne'
  rw [div_eq_mul_inv a,← Real.exp_neg,neg_sub] at v
  apply v.congr'
  filter_upwards [h,g.eventually (eventually_gt_atTop 1)] with N d u
  exact (alignment_eq u d).symm

theorem maximal_alignment : Tendsto (fun N => alignment N N) atTop (𝓝 1) := by
  have e : Tendsto (fun N : ℕ => (N:ℝ)/N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N d
    exact (div_self (by positivity : (N:ℝ) ≠ 0)).symm
  simpa using macroscopic (k := fun N => N) (.of_forall fun _ => le_rfl) tendsto_id e

theorem fixed_share {p : ℕ} (d : 1 < p) :
    Tendsto (fun N => share N p) atTop (𝓝 (1/(p:ℝ))) := by
  have z : Tendsto (fun N : ℕ => ((p:ℝ)-1)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have high := z.add_const (1/(p:ℝ))
  rw [zero_add] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high ?_ ?_
  · filter_upwards [eventually_ge_atTop p] with N hn
    exact share_floor (by omega) hn
  filter_upwards [eventually_ge_atTop p] with N hn
  exact (share_bounds d hn).2

theorem fixed_alignment {p : ℕ} (d : 1 < p) :
    Tendsto (fun N => alignment N p) atTop
      (𝓝 ((1/(p:ℝ)) / ∑ r ∈ Finset.range (p+1), (-1:ℝ)^r / r.factorial)) := by
  have b := le_of_tendsto_of_tendsto tendsto_const_nhds (fixed p)
    ((eventually_ge_atTop p).mono fun _ hn => (third d hn).le)
  have ne := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) b).ne'
  apply ((fixed_share d).div (fixed p) ne).congr'
  filter_upwards [eventually_ge_atTop p] with N hn
  exact (alignment_eq d hn).symm

end
end Theory.Giant.Sea
