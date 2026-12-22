import CheckLinearCrossing

/-!
# The first nonpositive spatial response

Test every physical point in a spatial ball, rounding in each finite
box. The threshold for the squared search radius divided by time is
(5 - √10) divided by the energy rate. The linear sign theorem guarantees
a nonempty search in all sufficiently late boxes.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {D d : ℝ} {x : ℕ × ℕ × ℕ}

/-- Infimum over the actual sign changes. A minimizer is unnecessary,
since rounding may make the contributing set half-open. -/
def firstCrossing (x : ℕ × ℕ × ℕ) :=
  sInf {d | M.Crosses d x}

theorem first_le (h : M.Crosses D x) : M.firstCrossing x ≤ D := by
  refine csInf_le ⟨0,?_⟩ h
  rintro _ ⟨z,_,u,_⟩
  exact (div_nonneg (sq_nonneg _) (stamp_pos _).le).trans u

theorem first_linear_bound :
    ∀ᶠ x in lateBoxes, M.firstCrossing x ≤ 1024 * stamp x.1 :=
  M.crossing_linear.mono fun _ b => M.first_le b

theorem shell_profile {z : ℝ} (u : z ∈ Icc (3:ℝ) 4) : shape z ≤ -(4/75) := by
  have p : 1 - 2*z/3 + z^2/15 ≤ -(2/5) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr u.1) (sub_nonneg.mpr u.2),u.1]
  have b : exp 2 < 15/2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
  have q : 2/15 ≤ exp (-z/2) := by
    apply le_trans _ (exp_le_exp.mpr (show -(2:ℝ) ≤ -z/2 by linarith only [u.2]))
    rw [exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (exp_pos _)]
    linarith only [b]
  unfold shape
  linarith only [mul_le_mul_of_nonneg_right p (exp_pos (-z/2)).le,q]

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.first_linear_bound
