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

theorem estimate_limit {b : ℝ → ℝ} (h : Tendsto b atTop (𝓝 0)) :
    Tendsto (estimate b) atTop (𝓝 shift) := by
  have a := limit.sub (h.comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at a
  exact a

theorem estimate_step {n : ℕ} (hn : 1 ≤ n) :
    estimate longBound n < estimate longBound (n+1) ∧
    estimate shortBound (n+1) < estimate shortBound n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := sandwich (q := (n:ℝ)+1) (by linarith)
  rw [add_sub_cancel_right,← charge_magnitude] at h
  simp only [estimate,sum_range_succ,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem cutoff {n : ℕ} (hn : 1 ≤ n) :
    estimate longBound n < shift ∧ shift < estimate shortBound n := by
  have p (m : ℕ) (hm : n+1 ≤ m) :
      estimate longBound (n+1) ≤ estimate longBound m ∧
      estimate shortBound m ≤ estimate shortBound (n+1) := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      have s := estimate_step (by omega : 1 ≤ k)
      exact ⟨ih.1.trans s.1.le,s.2.le.trans ih.2⟩
  have a := (eventually_ge_atTop (n+1)).mono p
  refine ⟨(estimate_step hn).1.trans_le ?_,lt_of_le_of_lt ?_ (estimate_step hn).2⟩
  · exact ge_of_tendsto (estimate_limit bounds_limit.2) (a.mono fun _ e => e.1)
  exact le_of_tendsto (estimate_limit bounds_limit.1) (a.mono fun _ e => e.2)

theorem width (n : ℕ) :
    estimate shortBound n - estimate longBound n =
      27820712/(405*((n:ℝ)*(n+1))^8) := by
  unfold estimate longBound
  ring

end
end Theory.PlaneWave.Wrapping
