import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Combining countably many compact tests into one smooth family

Normalize test n by a positive constant so all its derivatives
of order at most n have norm at most one. The resulting exponential
series is smooth at each real parameter and has the same support bound.
-/
namespace Theory.SmoothMixture
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normalize {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (r • g) x‖ ≤ 1 := by
  have e (i : ℕ) : BddAbove (range fun x => ‖iteratedFDeriv ℝ i g x‖) :=
    (hg.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
      ((hk.iteratedFDeriv i).comp_left norm_zero)
  choose R hR using e
  let M := 1 + ∑ j ∈ Finset.range (n+1), |R j|
  have h : 0 < M := by unfold M; positivity
  refine ⟨M⁻¹, inv_pos.mpr h, fun i hi x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), ← div_eq_inv_mul, div_le_one h]
  have a := hR i (mem_range_self x)
  have b := Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact a.trans ((le_abs_self _).trans (b.trans (le_add_of_nonneg_left zero_le_one)))

structure Family (K : Set X) where
  term : ℕ → X → ℝ
  smooth : ∀ n, ContDiff ℝ ∞ (term n)
  outside : ∀ n x, x ∉ K → term n x = 0
  control : ∀ n i, i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i (term n) x‖ ≤ 1

namespace Family
variable {K : Set X} (F : Family K)

theorem unit (n : ℕ) (x : X) : ‖F.term n x‖ ≤ 1 := by
  simpa only [norm_iteratedFDeriv_zero] using F.control n 0 (Nat.zero_le n) x

def mix (t : ℝ) (x : X) := ∑' n, (t^n / n.factorial : ℝ) • F.term n x

theorem smooth_mix (t : ℝ) : ContDiff ℝ ∞ (F.mix t) := by
  refine contDiff_tsum_of_eventually
    (f := fun n => (t^n / n.factorial : ℝ) • F.term n)
    (fun n => (F.smooth n).const_smul (t^n / n.factorial : ℝ)) (fun _ _ => Real.summable_pow_div_factorial ‖t‖) ?_
  intro i _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop i] with n hn
  intro x
  rw [iteratedFDeriv_const_smul_apply ((F.smooth n).contDiffAt.of_le (mod_cast le_top)),
    norm_smul, norm_div, norm_pow, Real.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (F.control n i hn x)

theorem vanish (t : ℝ) {x : X} (h : x ∉ K) : F.mix t x = 0 := by
  simp [mix, F.outside _ x h]

theorem support (hk : IsClosed K) (t : ℝ) : tsupport (F.mix t) ⊆ K :=
  closure_minimal (fun _ h => of_not_not (fun hx => h (F.vanish t hx))) hk

theorem compact (hk : IsCompact K) (t : ℝ) : HasCompactSupport (F.mix t) :=
  HasCompactSupport.intro hk (fun _ => F.vanish t)

end Family
end
end Theory.SmoothMixture
