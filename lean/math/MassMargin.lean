import math.MassSteps

/-!
# Increasing margins detect a gap above the candidate mass

If the margin increases at arbitrarily late indices, it increases
at every index. Its limit bounds the contribution after removing
the putative atom. The next mass edge follows from this bound.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real

variable {μ : Measure ℝ} {m η b : ℝ} (h : regular μ) (s : μ (Iio m) = 0)
include h s

theorem increasing (p : 0 < b)
    (k : ∃ᶠ n in atTop, 0 ≤ change b (value μ m) n) :
    Monotone (margin b (value μ m)) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  change 0 ≤ change b (value μ m) n
  by_contra! q
  apply k
  filter_upwards [eventually_ge_atTop n] with r hr
  apply not_le.mpr
  induction r,hr using Nat.le_induction with
  | base => exact q
  | succ r _ ih => exact (step_le h s b r).trans_lt (mul_neg_of_pos_of_neg p ih)

theorem margin_limit (b : ℝ) : Tendsto (margin b (value μ m)) atTop
    (𝓝 ((1-b) * μ.real {m})) := by
  rw [sub_mul,one_mul]
  exact ((residue h s).comp (tendsto_add_atTop_nat 1)).sub ((residue h s).const_mul b)

theorem margin_le (k : Monotone (margin b (value μ m))) (n : ℕ) :
    margin b (value μ m) n ≤ (1-b) * μ.real {m} :=
  ge_of_tendsto (margin_limit h s b) ((eventually_ge_atTop n).mono fun _ u => k u)

theorem margin_decay (k : Monotone (margin b (value μ m))) (n : ℕ) :
    value (μ.restrict {m}ᶜ) m (n+1) ≤ b * value (μ.restrict {m}ᶜ) m n := by
  have a := margin_le h s k n
  rw [margin] at a
  rw [← remove_atom h,← remove_atom h]
  linarith only [a]

theorem margin_gap (k : Monotone (margin (exp (-η)) (value μ m))) :
    μ (Ioo m (m+η)) = 0 := by
  have w : Antitone (value (μ.restrict {m}ᶜ) (m+η)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [shift,shift]
    refine (mul_le_mul_of_nonneg_left (margin_decay h s k n) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← exp_add,Nat.cast_succ,
      show η * (↑n + 1 + 1:ℝ) + -η = η*(n+1:ℝ) by ring]
  exact (gap_iff s).mpr (support_of_frequent (h.restrict _) (Eventually.of_forall
    (fun _ => w (Nat.zero_le _))).frequently)

end
end Theory.MassLaplace
