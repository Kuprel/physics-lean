import CheckGasBudgets

/-!
# The overlap cost vanishes at fine Wilson scales

The per-site allowance beats the fourth power of the native box
diameter. A fixed positive portion of the support exponent therefore
survives the growth of both exclusions. This estimate concerns the
weights in the expansion, independently of the signed sector ratios.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d : ℕ} {F : Frame G d} {o : Site c} {P : Coefficient F c}
  {A : Hol G} {R : Rep G c} {κ B : ℝ} {n : ℕ}
open Real

open WilsonPacking
variable {w : ℝ} {H : Activities G c} {p : BudgetPoint}

def overlapCost (A : History G) (m : ℕ) :=
  2 * A.levels.clock.forcedAllowance m *
    (((2 * (A.levels.budget m).B + 1)^4 : ℕ) : ℝ)

theorem cost_bound (A : History G) (m : ℕ) (h : 45 ≤ log (log (A.levels.clock.hatBeta m))) :
    overlapCost A m ≤ 1250 * exp (-log (log (A.levels.clock.hatBeta m))) := by
  let β := A.levels.clock.hatBeta m
  let x := log (log β)
  have y : 0 ≤ x := le_trans (by norm_num : (0:ℝ) ≤ 45) h
  have z : exp (2*x) = log β ^ 2 := by
    rw [two_mul,exp_add,show exp x = log β from exp_log (log_pos (A.levels.fits.delayed m)),sq]
  have u : (A.levels.clock.coverSize m : ℝ) ≤ exp (2*x) + 1 := by
    rw [z]
    exact (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have v : (2 * (A.levels.clock.coverSize m : ℝ) + 1)^4 ≤ (5 * exp (2*x))^4 := by
    have := one_le_exp (show 0 ≤ 2*x by positivity)
    gcongr
    linarith
  have t : A.levels.clock.forcedAllowance m ≤ exp (-(9*x)) := by
    change exp (-(exp (x^2) ^ ((1:ℝ)/5))) ≤ _
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp,neg_le_neg_iff]
    apply le_trans _ (add_one_le_exp _)
    have r : 45 ≤ x := h
    nlinarith
  change 2 * A.levels.clock.forcedAllowance m *
    (((2 * A.levels.clock.coverSize m + 1)^4 : ℕ) : ℝ) ≤ 1250 * exp (-x)
  push_cast
  apply (mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)) v
    (by positivity) (by positivity)).trans_eq
  rw [mul_pow,← exp_natCast_mul]
  push_cast
  rw [show (4:ℝ) * (2*x) = 8*x by ring]
  calc
    _ = 1250 * (exp (-(9*x)) * exp (8*x)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

theorem cost_limit (A : History G) (s : G.Simple) :
    Tendsto (overlapCost A) atTop (𝓝 0) := by
  have t : Tendsto A.levels.clock.hatBeta atTop atTop := by
    apply tendsto_atTop_mono (f := fun m => G.slopeConstant * A.S.scale m)
    · exact fun m => le_add_of_nonneg_left A.levels.clock.bar_pos.le
    exact Tendsto.const_mul_atTop (Gauge.slopeConstant_pos s) A.S.divergent
  have y := tendsto_log_atTop.comp (tendsto_log_atTop.comp t)
  have z := (tendsto_exp_neg_atTop_nhds_zero.comp y).const_mul 1250
  rw [mul_zero] at z
  apply squeeze_zero' _ _ z
  · exact Eventually.of_forall fun m => by
      unfold overlapCost Calendar.forcedAllowance
      positivity
  filter_upwards [y.eventually (eventually_ge_atTop 45)] with m h
  exact cost_bound A m h

def margin (A : History G) := (A.levels.budget 0).supportExponent/2

theorem margin_pos (A : History G) : 0 < margin A :=
  half_pos (A.levels.budget 0).exponent_pos

theorem retain_margin (A : History G) (s : G.Simple) :
    ∀ᶠ m in atTop, margin A ≤ (A.levels.budget m).supportExponent - overlapCost A m := by
  filter_upwards [(cost_limit A s).eventually (gt_mem_nhds (margin_pos A))] with m h
  have z : (A.levels.budget 0).supportExponent ≤ (A.levels.budget m).supportExponent :=
    A.levels.fits.deepExp (Nat.zero_le m)
  unfold margin at h ⊢
  linarith

theorem price_lower {H T : Support c} {S : ℕ → Support c} {k : ℕ}
    {root : ℕ → Prop} {next : Support c → ℕ → Prop}
    (p : Spread S (fun i => coverNumber R.p.B (S i)) root next H T k)
    (h : 0 ≤ w) :
    exp ((R.p.supportExponent - 2*w*(((2*R.p.B+1)^4 : ℕ) : ℝ))*k) ≤
      WilsonPacking.price R.p.supportExponent (2*w) H T k :=
  p.price_bound (fun i => cover_volume R.p.B (S i)) (by positivity)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.cost_bound
#print axioms WilsonPublicCheck.Blocking.cost_limit
#print axioms WilsonPublicCheck.Blocking.retain_margin
#print axioms WilsonPublicCheck.Blocking.price_lower
