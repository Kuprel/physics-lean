import math.FiniteGap

/-!
# Solving for the massive modes

For a finite quadratic field with a standard kinetic term, solve the
Fourier mode equation at squared momentum z times half the lower bound `d`.
The bound supplies absolute convergence on the entire closed unit interval.
-/
namespace Theory.FiniteGap.Gap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Gap E) (x : E) {z : ℝ}

def term : ℕ → E
  | 0 => G.inverse x
  | n+1 => G.step (term n)

theorem decay (n : ℕ) : ‖G.term x n‖ ≤ (1/2 : ℝ)^n * ‖G.inverse x‖ := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,pow_succ',mul_assoc]
    exact (G.contraction _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem converges (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Summable fun n : ℕ => z^n • G.term x n := by
  let := FiniteDimensional.completeSpace ℝ E
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_right ‖G.inverse x‖) fun n => ?_
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hz.1 _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz.1 hz.2)).trans
    (G.decay x n)

def response (z : ℝ) := ∑' n : ℕ, z^n • G.term x n

theorem recursion (hz : z ∈ Set.Icc (0:ℝ) 1) :
    G.response x z = G.inverse x + z • G.step (G.response x z) := by
  have hs := G.converges x hz
  unfold response
  rw [G.step.map_tsum hs,
    ← (G.step.summable hs).tsum_const_smul z,hs.tsum_eq_zero_add,pow_zero,one_smul,term]
  congr 1
  apply tsum_congr
  intro n
  rw [term,map_smul,smul_smul,pow_succ']

/-- Elimination is defined by the field equation, independently of the series. -/
def solves (z : ℝ) (y : E) := G.D y = x + (z * (G.d/2)) • y

theorem equation (hz : z ∈ Set.Icc (0:ℝ) 1) :
    G.solves x z (G.response x z) := by
  have e := congrArg G.D (G.recursion x hz)
  rw [map_add,map_smul,step,smul_apply,map_smul,G.solve,G.solve,smul_smul] at e
  exact e

omit [FiniteDimensional ℝ E] in
theorem unique (hz : z ∈ Set.Icc (0:ℝ) 1) {y y' : E}
    (hy : G.solves x z y) (hy' : G.solves x z y') : y = y' := by
  have h := G.estimate (y - y')
  rw [map_sub,hy,hy',add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (mul_nonneg hz.1 (half_pos G.positive).le)] at h
  by_contra ne
  have hp := mul_pos G.positive (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have hh := mul_le_of_le_one_left hp.le hz.2
  nlinarith

theorem eliminate (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∃! y, G.solves x z y :=
  ⟨_,G.equation x hz,fun _ h => G.unique x hz h (G.equation x hz)⟩

end
end Theory.FiniteGap.Gap
