import math.BMNWrapTail
import physics.BMNWrapRational

/-!
# Certified bounds for any nonempty cutoff on virtual charges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Filter Topology Finset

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

end
end Theory.PlaneWave.Wrapping
