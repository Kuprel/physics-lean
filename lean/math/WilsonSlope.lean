import math.WilsonHankel

/-!
# A common sampling step for correlations with exponentially small derivative
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
noncomputable section
open Real Filter Topology Set

def Slope (Q : ℝ → ℝ) (γ : ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
    DifferentiableAt ℝ Q L ∧ |deriv Q L| ≤ B * L^3 * exp (-γ * L)

variable {Q : ℝ → ℝ} {γ τ : ℝ}

theorem Slope.improve (h : Slope Q γ) (p : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ Q x ∧ |deriv Q x| ≤ exp (-(γ/2)*x) := by
  obtain ⟨B,_,k⟩ := h
  have u := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℕ):ℝ) (γ/2) (half_pos p)
  have a := (tendsto_const_nhds (x:=B)).mul u
  simp only [rpow_natCast,mul_zero] at a
  filter_upwards [k,a.eventually (gt_mem_nhds zero_lt_one)] with x ⟨f,b⟩ d
  refine ⟨f,b.trans ?_⟩
  rw [show -γ*x = -(γ/2)*x + -(γ/2)*x by ring,exp_add,← mul_assoc, mul_assoc B]
  exact mul_le_of_le_one_left (exp_pos _).le (le_of_lt d)

theorem Slope.steps (h : Slope Q γ) (p : 0 < γ) (t : 0 < τ) :
    ∀ᶠ i : ℕ in atTop, ∀ a : ℝ, 2*(τ*i) ≤ a →
      |Q (a+τ) - Q a| ≤ τ * exp (-γ*τ)^i := by
  obtain ⟨m,k⟩ := eventually_atTop.1 (h.improve p)
  have w := (tendsto_natCast_atTop_atTop.const_mul_atTop t).const_mul_atTop
    (show (0:ℝ) < 2 by norm_num)
  filter_upwards [w.eventually (eventually_ge_atTop m)] with i hi
  intro a b
  have d (x : ℝ) (hx : a ≤ x) := k x ((hi.trans b).trans hx)
  have u : ∀ x ∈ Ico a (a+τ), ‖deriv Q x‖ ≤ exp (-γ*τ)^i := by
    intro x hx
    rw [Real.norm_eq_abs,← exp_natCast_mul]
    apply (d x hx.1).2.trans
    rw [exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (b.trans hx.1) p.le]
  have e := norm_image_sub_le_of_norm_deriv_le_segment' (f:=Q)
    (fun x hx => (d x hx.1).1.hasDerivAt.hasDerivWithinAt)
      u (a+τ) ⟨by linarith,le_rfl⟩
  rwa [Real.norm_eq_abs,add_sub_cancel_left,mul_comm] at e


def duration (γ : ℝ) := log 16 / γ

theorem duration_pos (p : 0 < γ) : 0 < duration γ :=
  div_pos (log_pos (by norm_num)) p

theorem Slope.sparse {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {f : ℝ → Y}
    (h : Slope Q γ) (p : 0 < γ) (b : Path K D Q f) :
    WilsonHankel.sparse K f (duration γ) := by
  let r := duration γ
  have t : 0 < r := duration_pos p
  have v : exp (-γ*r) = 1/16 := by
    dsimp only [r,duration]
    rw [neg_mul,mul_div_cancel₀ _ p.ne',exp_neg,exp_log (by norm_num),one_div]
  refine ⟨2*r,Eventually.frequently ?_⟩
  filter_upwards [h.steps p t] with i e
  have a := e (2*(r*i)) le_rfl
  have c := e (2*(r*i)+r) (le_add_of_nonneg_right t.le)
  rw [v,abs_le] at a c
  rw [b.stride_eq (by change 0 ≤ r*i; positivity) t.le]
  change Q (2*(r*i)+2*r) - 2*Q (2*(r*i)+r) + Q (2*(r*i)) ≤ _
  rw [show 2*(r*i)+2*r = 2*(r*i)+r+r by ring]
  linarith only [a.1,c.2]

theorem slope_constant (b γ : ℝ) : Slope (fun _ => b) γ :=
  ⟨0,le_rfl,Eventually.of_forall fun _ => ⟨differentiableAt_const _,by simp⟩⟩


end
end Theory.WilsonHankel
