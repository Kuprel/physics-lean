import math.ChargeRatios

/-!
# Recovering a plateau-subtracted geometric bound from successive drops

Neither the plateau nor an absolute normalization must be known when
testing the rate.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open MassLaplace LaplaceTests
variable {F : ℝ → ℝ} {m q c : ℝ} {u : ℕ → ℝ}

theorem obs_top : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem step_envelope (l : Tendsto u atTop (𝓝 c))
    (v : ∀ n, cools q u n) (n : ℕ) :
    u (n+1)-c ≤ q*(u n-c) := by
  have a : Monotone fun k => u (k+1) - q*u k := by
    apply monotone_nat_of_le_succ
    intro k
    have e := v k
    unfold cools at e
    linarith only [e]
  have t := (l.comp (tendsto_add_atTop_nat 1)).sub (l.const_mul q)
  have b : u (n+1) - q*u n ≤ c-q*c := ge_of_tendsto t
    ((eventually_ge_atTop n).mono fun _ p => a p)
  linarith only [b]

theorem scaled_envelope (l : Tendsto F atTop (𝓝 c)) (h : Antitone (scaledDrop m F)) (n : ℕ) :
    observations F n - c ≤ (exp m * (F 1-c)) * exp (-m*(n+1:ℝ)) := by
  have v (j : ℕ) : cools (exp (-m)) (observations F) j := by
    rw [cools_iff]
    have e := sub_nonpos.mpr (h (Nat.le_succ j))
    rw [scaledDrop,defect_step,neg_mul,neg_nonpos] at e
    exact nonneg_of_mul_nonneg_right e (exp_pos _)
  induction n with
  | zero =>
    rw [observations,Nat.cast_zero,zero_add,mul_one,mul_right_comm,← exp_add,
      add_neg_cancel,exp_zero,one_mul]
  | succ n r =>
    refine (step_envelope (l.comp obs_top) v n).trans
      ((mul_le_mul_of_nonneg_left r (exp_pos _).le).trans_eq ?_)
    rw [mul_left_comm,← exp_add,Nat.cast_succ]
    ring_nf

theorem gap_at_rate (v : Varies F) (l : Tendsto F atTop (𝓝 c)) :
    ∀ n, observations F n - c ≤ (exp (dropRate F)*(F 1-c))*exp (-dropRate F*(n+1:ℝ)) :=
  scaled_envelope l (v.iff.mp le_rfl)

end
end Theory.ChargeDecay
