import Mathlib
import math.Irreducible

/-!
# Comparing natural multiples of two readings

Order comparisons between finite collections detect proportionality.
The two families need only be defined on the given set of inputs.
No addition operation on the inputs or continuity of either reading
is required.
-/
namespace Theory.CopyComparison

/-- Cross multiplication from comparisons of whole copies. A strict
discrepancy would exceed the cost of rounding up one copy. -/
theorem cross_le {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (cmp : ∀ n m : ℕ, (n : ℝ) * a ≤ m * b → (n : ℝ) * A ≤ m * B) :
    A * b ≤ a * B := by
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt (b * B / (A * b - a * B))
  have gap := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  let x := (n : ℝ) * a / b
  let m := ⌊x⌋₊ + 1
  have up : (n : ℝ) * a ≤ m * b := by
    apply (div_le_iff₀ hb).mp
    simpa only [m,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have down : (m : ℝ) * b ≤ (n : ℝ) * a + b := by
    have hx : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg n) ha.le) hb.le
    have h := (le_div_iff₀ hb).mp (Nat.floor_le hx)
    dsimp only [m]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add_left h _
  have p := mul_le_mul_of_nonneg_right (cmp n m up) hb.le
  have q := mul_le_mul_of_nonneg_right down hB
  linarith only [gap,p,q]

variable {S : Type*} (w f : S → ℝ)

/-- Compare only positive-weight entries. -/
def PreservesOrder : Prop :=
  ∀ s t, 0 < w s → 0 < w t → ∀ n m : ℕ,
    (n : ℝ) * w s ≤ m * w t → (n : ℝ) * f s ≤ m * f t

theorem proportional_iff {s₀ : S} (hs : 0 < w s₀) (hf : 0 < f s₀) :
    PreservesOrder w f ↔ ∃! c : ℝ, 0 < c ∧ ∀ s, 0 < w s → f s = c * w s := by
  constructor
  · intro cmp
    refine ⟨f s₀ / w s₀,⟨div_pos hf hs,?_⟩,?_⟩
    · intro t ht
      have nonneg : 0 ≤ f t := by
        simpa using cmp t t ht ht 0 1 (by simpa using ht.le)
      have a := cross_le ht hs hf.le (cmp t s₀ ht hs)
      have b := cross_le hs ht nonneg (cmp s₀ t hs ht)
      rw [div_mul_eq_mul_div,eq_div_iff hs.ne']
      linarith only [a,b]
    · rintro c ⟨_,p⟩
      exact (eq_div_iff hs.ne').mpr (p _ hs).symm
  · rintro ⟨c,⟨hc,p⟩,_⟩ s t hs ht n m h
    rw [p s hs,p t ht,mul_left_comm (n : ℝ),mul_left_comm (m : ℝ)]
    exact mul_le_mul_of_nonneg_left h hc.le

end Theory.CopyComparison
