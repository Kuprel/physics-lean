import CheckStrongCrossing

/-!
# Spatial second differences in a zero-rate limit

Write L(s) for the loss of the reflected signal after translation.
At late times of small decay rate some integer d far beyond any
fixed multiple of √t must have L(2d) very close to 4 L(d). The
integer grid is exact on every cutoff in the Wilson trajectory.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open WilsonForms WilsonForms.Combo

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ} {D s q : ℝ}

def sideLoss (i : Axis) (n : ℕ) (s : ℝ) := M.level n - M.offAxis i n s

theorem side_even (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    M.offAxis i n (-s) = M.offAxis i n s :=
  Quartic.increment_same M.covariant_density a a (neg_sq s) (stamp_pos _)

def DoublingBound (i : Axis) (D q : ℝ) (n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → D*stamp n ≤ (d:ℝ)^2 → 2*(d:ℝ) ≤ stamp n+2 →
    M.sideLoss i n (2*d) ≤ q*M.sideLoss i n d

theorem dyadic_loss (w : M.DoublingBound i D q n) (v : 0 ≤ q)
    {d : ℕ} (p : 0 < d) (e : D*stamp n ≤ (d:ℝ)^2)
    {k : ℕ} (h : (2:ℝ)^k*d ≤ stamp n+2) :
    M.sideLoss i n (2^k*d) ≤ q^k*M.sideLoss i n d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have j : (d:ℝ) ≤ 2^k*d :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc] at h ⊢
    have g := w (2^k*d) (by positivity) (by
      push_cast; exact e.trans (pow_le_pow_left₀ (by positivity) j 2)) (by push_cast; exact h)
    push_cast at g
    rw [pow_succ' q,mul_assoc q]
    have o : 0 ≤ (2:ℝ)^k*d := by positivity
    exact g.trans (mul_le_mul_of_nonneg_left (ih (by linarith only [h,o])) v)

end MatchedModel
end
end WilsonPublicCheck
