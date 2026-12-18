import math.SheetCalibration
import math.StaticExperiments

/-!
# Finite cells storing a uniform message

The joint outcomes include the message and the internal state of the
memory. A label can occur in several outcomes. Each individual outcome
therefore has probability at most the reciprocal of the message count.
-/
namespace Theory
noncomputable section
open Set Real Spacelike MeasureTheory

namespace StorageReadings

structure Register (W : ℕ) where
  size : ℕ
  tag : Fin size → Fin W
  p : Fin size → ℝ
  possible : ∀ i, p i ∈ Ioo (0:ℝ) 1
  total : ∑ i, p i = 1
  uniform : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => tag i = j), p i = 1 / (W : ℝ)

variable {W : ℕ}

def entropy (R : Register W) := ∑ i, R.p i * (-log (R.p i))

theorem Register.outcomes (R : Register W) : 0 < R.size := by
  have hn : 0 < R.size := by
    by_contra! h
    have ht := R.total
    have he : Finset.univ = (∅ : Finset (Fin R.size)) := by
      ext i
      exact (not_lt_of_ge (Nat.zero_le i.val) (i.isLt.trans_le h)).elim
    rw [he,Finset.sum_empty] at ht
    exact zero_ne_one ht
  exact hn

/-- Normalization forces at least one outcome, and its tag is a message. -/
theorem Register.messages (R : Register W) : 0 < W :=
  Nat.zero_lt_of_lt (R.tag ⟨0,R.outcomes⟩).isLt

theorem bound (R : Register W) : log W ≤ entropy R := by
  have hw := R.messages
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  calc
    _ = ∑ i, R.p i * log W := by rw [← Finset.sum_mul,R.total,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (R.possible i).1.le
      have p : R.p i ≤ 1 / (W:ℝ) := by
        rw [← R.uniform (R.tag i)]
        exact Finset.single_le_sum (f := R.p) (fun j _ => (R.possible j).1.le)
          (by simp)
      have h := Real.log_le_log (R.possible i).1 p
      rw [Real.log_div one_ne_zero hw'.ne',Real.log_one,zero_sub] at h
      exact le_neg.mpr h

theorem positive (R : Register W) : 0 < entropy R := by
  have hn := R.outcomes
  exact Finset.sum_pos (fun i _ =>
    mul_pos (R.possible i).1 (neg_pos.mpr (Real.log_neg (R.possible i).1 (R.possible i).2)))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩

variable {X : Type} [MeasurableSpace X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ}

def FiniteCells (D : Sweep (Measure.count (α := X))) (r : X → Set ℝ) : Prop :=
  ∀ y, ∃ n : ℕ, ∃ a b : Fin n → ℝ, r y = (⋃ i, Icc (a i) (b i)) ∧
    ∀ i, 0 ≤ a i ∧ b i ≤ D.L y

theorem cover_of_cells (C : Cones X) (cells : FiniteCells D r) :
    C.Covers D.L r ∧ ∀ y, MeasurableSet (r y) := by
  constructor
  · intro y x hx
    apply (C.past_iff D.length).mpr
    obtain ⟨n,a,b,e,ends⟩ := cells y
    rw [e] at hx
    obtain ⟨i,lo,hi⟩ := mem_iUnion.mp hx
    exact ⟨(ends i).1.trans lo,hi.trans (ends i).2⟩
  · intro y
    obtain ⟨n,a,b,e,_⟩ := cells y
    rw [e]
    exact MeasurableSet.iUnion fun _ => measurableSet_Icc

end StorageReadings
end
end Theory
