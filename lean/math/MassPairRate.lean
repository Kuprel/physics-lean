import math.MassPairDefect

/-!
# An isolated atom from exponential relative accuracy of two readings

The strict comparison excludes a zero sequence. It uses no reference
weight and can hold along any unbounded subsequence.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real LaplaceTests

variable {μ : Measure ℝ} {u : ℕ → ℝ} {F : ℝ → ℝ} {m η C : ℝ}

def tracks (a η : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  (1-exp (-η*(n+1:ℝ)))*a*u n < u (n+1)

theorem tracks_one (η : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    tracks 1 η u n ↔ defect η u n < u n := by
  rw [tracks,mul_one,defect,neg_mul,exp_neg,sub_mul,
    one_mul,← div_eq_inv_mul,mul_comm (exp _),← lt_div_iff₀ (exp_pos _)]
  exact sub_lt_comm

theorem tracks_iff (r : Represents F μ) (m η : ℝ) (n : ℕ) :
    tracks (exp (-m)) η (observations F) n ↔ tracks 1 η (value μ m) n := by
  rw [tracks,tracks,mul_one,value_eq r,value_eq r,← mul_lt_mul_iff_right₀
    (exp_pos (m*(↑(n+1:ℕ)+1:ℝ)))]
  simp only [Nat.cast_succ]
  have e : exp (m*(n+1+1:ℝ))*exp (-m) = exp (m*(n+1:ℝ)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← e]
  constructor <;> intro h <;> linarith only [h]

theorem tracks_isolated (h : regular μ) (s : μ (Iio m) = 0)
    (p : 0 < η) (k : ∃ᶠ n in atTop, tracks 1 η (value μ m) n) :
    isolated μ m η := by
  have j := k.mono fun n u => ((tracks_one _ _ _).mp u).le.trans (bound h s n)
  have g := defect_gap h s j
  refine (isolation_by_signs h s p).mpr ?_
  have t := (decay (neg_neg_of_pos p)).eventually
    (gt_mem_nhds (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr p))))
  refine (k.and_eventually t).mono fun n v => ⟨?_,change_nonneg h s g n⟩
  obtain ⟨f,e⟩ := v
  rw [tracks,mul_one] at f
  rw [margin,sub_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [e]) (nonneg μ m n)) f

theorem tracks_eventually (h : regular μ) (s : isolated μ m η) (p : 0 < η) :
    ∀ᶠ n in atTop, tracks 1 (η/2) (value μ m) n := by
  obtain ⟨u,C,_,f⟩ := uniform_of_isolated h s
  have l := (decay (neg_neg_of_pos (half_pos p))).const_mul C
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds u)] with n v
  have a (i : ℕ) : μ.real {m} ≤ value μ m i := by
    rw [← sub_nonneg,remove_atom h]
    exact nonneg _ _ _
  have w : value μ m n - value μ m (n+1) ≤ C * exp (-η*(n+1:ℝ)) :=
    (sub_le_sub_left (a _) _).trans ((le_abs_self _).trans (f n))
  rw [tracks,mul_one,sub_mul,one_mul,sub_lt_comm]
  refine lt_of_le_of_lt w ?_
  rw [show C * exp (-η*(n+1:ℝ)) =
      exp (-(η/2)*(n+1:ℝ)) * (C * exp (-(η/2)*(n+1:ℝ))) by
        rw [mul_left_comm,← exp_add]; ring_nf]
  exact mul_lt_mul_of_pos_left (lt_of_lt_of_le v (a n)) (exp_pos _)

end
end Theory.MassLaplace
