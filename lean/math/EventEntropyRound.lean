import math.EventEntropySwap
import math.EventEntropyFlux

/-!
# An integer model driven only by a positive spectrum

Start with one state. At each step add the ceiling of the current
dimension divided by the normalized occupation. This is a consistency
witness for the rate assumption. No radius or area enters the rule.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

def rounded (t : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rounded t n + ⌈(rounded t n:ℝ)/t n⌉₊

namespace rounded
variable {t : ℕ → ℝ} (p : ∀ n, 0 < t n)

theorem positive (t : ℕ → ℝ) (n : ℕ) : 0 < rounded t n := by
  induction n with
  | zero => simp [rounded]
  | succ n h => rw [rounded]; omega

def system (t : ℕ → ℝ) := model (rounded t) (positive t)

include p

theorem floor (n : ℕ) : n+1 ≤ rounded t n := by
  induction n with
  | zero => simp [rounded]
  | succ n h =>
    rw [rounded]
    have a := positive t n
    have b := Nat.ceil_pos.mpr (div_pos (show 0 < (rounded t n:ℝ) by positivity) (p n))
    omega

theorem bounds (n : ℕ) :
    1 ≤ (system t).net n*t n ∧ (system t).net n*t n < 1+t n/(n+1:ℝ) := by
  have a := positive t n
  have b : 0 < (rounded t n:ℝ) := by positivity
  have w := p n
  have e : (system t).net n = (⌈(rounded t n:ℝ)/t n⌉₊ : ℝ) / rounded t n := by
    rw [States.net_eq,States.count_ratio]
    change (rounded t (n+1):ℝ)/(rounded t n:ℝ) - 1 = _
    rw [rounded,Nat.cast_add]
    field_simp
    ring
  rw [e,div_mul_eq_mul_div]
  have u := (div_le_iff₀ w).mp (Nat.le_ceil ((rounded t n:ℝ)/t n))
  refine ⟨(one_le_div b).mpr u,?_⟩
  have v := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos b w).le) w
  rw [add_mul,div_mul_cancel₀ _ w.ne',one_mul] at v
  have h : (n:ℝ)+1 ≤ rounded t n := by exact_mod_cast floor p n
  refine lt_of_lt_of_le (div_lt_div_of_pos_right v b) ?_
  rw [add_div,div_self b.ne']
  exact add_le_add_right (div_le_div_of_nonneg_left w.le (by positivity) h) _

theorem agrees (slow : Tendsto (fun n : ℕ => t n/(n+1:ℝ)) atTop (𝓝 0)) :
    (system t).Agrees t := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using! slow.const_add 1) (fun n => (bounds p n).1)
    (fun n => (bounds p n).2.le)

end rounded

namespace Ladder
variable {G : ℝ} (L : Ladder G)

theorem positive (n : ℕ) : 0 < L.light n := by
  rw [L.spectrum]
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (L.z_pos n)))

theorem realizes (slow : Tendsto (fun n : ℕ => L.light n/(n+1:ℝ)) atTop (𝓝 0)) :
    ∃ S : States, S.count 0 = 1 ∧ S.Agrees L.light ∧
      Tendsto (fun n => log (S.count n)/(L.area n/G)) atTop (𝓝 (1/4)) := by
  have r := rounded.agrees L.positive slow
  exact ⟨rounded.system L.light,rfl,r,States.quarter _ L r L.spectrum⟩

end Ladder

end
end Theory.EventGeometry.Entropy
