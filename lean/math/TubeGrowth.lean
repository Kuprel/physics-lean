import math.TwoTimeLimit

/-!
# Polynomial control up to both real edges

Use the order of the Euclidean error as a free parameter in the
three-lines argument. Near the boundary the required order grows
inversely with the angular margin. A moment estimate of degree d
then costs at most the inverse d-th power of this margin.
-/
namespace Theory.TubeGrowth
open TwoTimeLimit HeatInsertions Filter Topology
noncomputable section

def cost (M : ℝ) (d k : ℕ) := Real.sqrt ((M*(k+1:ℝ))^(d*(k+1)))

def Estimate (F : ℕ → ℂ × ℂ → ℂ) (G : ℝ → ℝ → ℂ) (d : ℕ) : Prop :=
  ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ (k n : ℕ) (s r : ℝ), 0 ≤ s → 0 ≤ r →
    ‖F n (euclidean s r) - G s r‖ ≤ C*cost M d k / height n ^ k

variable {a M C B : ℝ} {d k : ℕ}

theorem order (p : 1/2 ≤ a) (q : a < 1) :
    ∃ k : ℕ, a+1/2 ≤ k*(1-a) ∧ (k+1:ℝ)*(1-a) ≤ 2 := by
  have r := sub_pos.mpr q
  have t : 0 ≤ a+1/2 := by linarith
  let b := (a+1/2)/(1-a)
  have h := (div_le_iff₀ r).mp (Nat.le_ceil b)
  have j := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ b by unfold b; positivity)) r
  unfold b at j
  rw [add_mul,div_mul_cancel₀ _ r.ne'] at j
  exact ⟨_,h,by linarith only [j,p]⟩

theorem expense (m : 1 ≤ M) (q : a < 1) (u : (k+1:ℝ)*(1-a) ≤ 2) :
    cost M d k ^ (1-a) * (1-a)^d ≤ (2*M)^d := by
  have h : 1 ≤ M*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le m (by simp)
  have t := zero_le_one.trans h
  have r := sub_pos.mpr q
  rw [cost,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul t,← Real.rpow_mul t]
  calc
    _ ≤ (M*(k+1:ℝ))^(d:ℝ) * (1-a)^d := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h ?_) (by positivity)
      push_cast
      linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) d)]
    _ ≤ _ := by
      rw [Real.rpow_natCast,← mul_pow,mul_assoc,mul_comm (2:ℝ)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left u (by linarith)) d

theorem angle {z : ℂ} {R r : ℝ} (p : 0 < r) (b : ‖z‖ ≤ R) (u : z.im < 0)
    (v : r*(4*R) ≤ -z.im) : sector (1-r) z := by
  have x : 0 < (z*Complex.I).re := by simpa using u
  have w := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl x)
  have t := Real.sin_le (sub_nonneg.mpr w.le)
  rw [Real.sin_pi_div_two_sub,Real.cos_abs] at t
  have m := mul_le_mul_of_nonneg_left t (norm_nonneg (z*Complex.I))
  rw [Complex.norm_mul_cos_arg,Complex.norm_mul,Complex.norm_I,mul_one,Complex.mul_I_re] at m
  have n := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr w.le)
  have h : 0 < R := lt_of_lt_of_le (norm_pos_iff.mpr (by intro e; simp [e] at u)) b
  have a := (mul_le_mul_iff_right₀ h).mp
    (show R*(4*r) ≤ R*(Real.pi/2-|(z*Complex.I).arg|) by linarith only [v,m,n])
  exact ⟨u,by linarith only [a,p,mul_lt_mul_of_pos_right Real.pi_lt_four p]⟩

/-- A bound with the same degree in inverse depth and in the norm of the times. -/
def Growth (W : ℂ × ℂ → ℂ) (d : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : ℂ × ℂ) (y : ℝ), 0 < y → y ≤ 1 →
    y ≤ -z.1.im → y ≤ -z.2.im → ‖W z‖ * y^d ≤ D*(1+‖z‖)^d

end
end Theory.TubeGrowth
