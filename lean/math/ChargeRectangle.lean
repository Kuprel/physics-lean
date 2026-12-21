import Mathlib

/-!
# Decay at the midpoint of a complex strip

A quadratic multiplier transfers exponential bounds on finite
horizontal edges to the midpoint. Larger rectangles lose an
arbitrarily small amount in the exponential rate.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open Bornology Metric
variable {K a b r C : ℝ}

def mid : ℂ := ((π/2:ℝ):ℂ)*Complex.I

def rectangle (K : ℝ) := Ioo (-K) K ×ℂ Ioo 0 π

def barrier (K : ℝ) (z : ℂ) := 1 - (z * (z - π * Complex.I)) * (↑((K^2)⁻¹:ℝ) : ℂ)

theorem barrier_re (K : ℝ) (z : ℂ) :
    (barrier K z).re = 1 - (z.re^2 + z.im * (π-z.im))/K^2 := by
  simp only [barrier,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re]
  ring

theorem barrier_le (K : ℝ) {z : ℂ} (p : z.im ∈ Icc 0 π) :
    (barrier K z).re ≤ 1 := by
  rw [barrier_re]
  exact sub_le_self _ (div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg p.1 (sub_nonneg.mpr p.2))) (sq_nonneg _))

theorem barrier_edge (p : 0 < K) {z : ℂ} (h : z.im ∈ Icc 0 π)
    (e : z.re = -K ∨ z.re = K) : (barrier K z).re ≤ 0 := by
  have v : z.re^2 = K^2 := by rcases e with u|u <;> simp [u]
  rw [barrier_re,v,sub_nonpos,le_div_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (mul_nonneg h.1 (sub_nonneg.mpr h.2))

theorem barrier_large (q : a < b) :
    ∃ K : ℝ, 0 < K ∧ a ≤ b * (barrier K mid).re := by
  obtain ⟨K,e⟩ := exists_gt (max 1 (b*(mid.re^2 + mid.im * (π-mid.im))/(b-a)))
  obtain ⟨u,v⟩ := max_lt_iff.mp e
  have i : 0 < K := by linarith
  have t := (div_lt_iff₀ (sub_pos.mpr q)).mp v
  refine ⟨K,i,?_⟩
  rw [barrier_re,mul_sub,mul_one,le_sub_comm,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [t,mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith)
    (sub_nonneg.mpr q.le)]

theorem rectangle_bound (p : 0 < K) (q : 0 ≤ b) (l : 0 ≤ r)
    {f : ℂ → ℂ} (h : DiffContOnCl ℂ f (rectangle K))
    (u : ∀ z : ℂ, z.im ∈ Icc 0 π → ‖f z‖ ≤ C)
    (j : ∀ z : ℂ, z.re ∈ Icc (-K) K → z.im = 0 ∨ z.im = π →
      ‖f z‖ ≤ exp (-b*r)) :
    exp (b*r*(barrier K mid).re) * ‖f mid‖ ≤ max C 1 := by
  let g (z : ℂ) := Complex.exp (((b*r:ℝ):ℂ) * barrier K z)
  have e (z : ℂ) : ‖g z‖ = exp (b*r*(barrier K z).re) := by
    simp only [g,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  have c : Differentiable ℂ g := by unfold g barrier; fun_prop
  have w : mid ∈ rectangle K := by
    have t : mid.re = 0 := by simp [mid]
    have a : mid.im = π/2 := by simp [mid]
    rw [rectangle,Complex.mem_reProdIm]
    exact ⟨by rw [t]; exact ⟨neg_lt_zero.mpr p,p⟩,by
      rw [a]; exact ⟨half_pos pi_pos,half_lt_self pi_pos⟩⟩
  rw [← e,← norm_mul]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => g z * f z)
    ((isBounded_Ioo (-K) K).reProdIm (isBounded_Ioo 0 π)) (c.diffContOnCl.smul h) ?_
    (subset_closure w)
  intro z hz
  rw [Complex.frontier_reProdIm,closure_Ioo (neg_lt_self p).ne,
    frontier_Ioo pi_pos,closure_Ioo pi_pos.ne,frontier_Ioo (neg_lt_self p)] at hz
  rw [norm_mul,e]
  rcases hz with a|a
  · have k : z.im = 0 ∨ z.im = π := a.2
    have m : z.im ∈ Icc 0 π := k.elim (fun d => d.symm ▸ left_mem_Icc.mpr pi_pos.le)
      (fun d => d.symm ▸ right_mem_Icc.mpr pi_pos.le)
    refine (mul_le_mul (exp_le_exp.mpr (mul_le_of_le_one_right
      (mul_nonneg q l) (barrier_le K m))) (j z a.1 k) (norm_nonneg _)
      (exp_pos _).le).trans ?_
    rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
    exact le_max_right _ _
  have g' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg q l) (barrier_edge p a.2 a.1)
  refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr g')).trans ?_
  exact (u z a.2).trans (le_max_left _ _)

end
end Theory.ChargeDecay
