import Mathlib
import math.Irreducible

/-!
# Counting a window by canonical weights

A majorant controls the discarded states by a summable nonnegative
function. Inside the window, compare each weight with its two extrema.
Finiteness follows from convergence of the partition sum.
-/

namespace Theory.WindowCount
noncomputable section
open Filter Topology Real Set
variable {ι : Type*} {w : ι → ℝ} {B C : ℝ} {P Q : ι → Prop}

def Tail (w : ι → ℝ) (P : ι → Prop) (B : ℝ) :=
  ∃ g : ι → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧ (∑' i, g i) ≤ B ∧ ∀ i, P i → w i ≤ g i

theorem Tail.union (h : Tail w P B) (k : Tail w Q C) :
    Tail w (fun i => P i ∨ Q i) (B+C) := by
  obtain ⟨g,hg,ng,bg,eg⟩ := h
  obtain ⟨f,hf,nf,bf,ef⟩ := k
  refine ⟨g+f,hg.add hf,fun i => add_nonneg (ng i) (nf i),?_,?_⟩
  · simp only [Pi.add_apply,hg.tsum_add hf]
    exact add_le_add bg bf
  · rintro i (hi|hi)
    · exact (eg i hi).trans (le_add_of_nonneg_right (nf i))
    exact (ef i hi).trans (le_add_of_nonneg_left (ng i))

theorem finite (h : Summable w) (U : Set ι) (a : ℝ) (hp : 0 < a)
    (hU : ∀ i ∈ U, a ≤ w i) : U.Finite := by
  have he : {i | w i < a} ∈ (cofinite : Filter ι) :=
    h.tendsto_cofinite_zero (gt_mem_nhds hp)
  exact (mem_cofinite.mp he).subset fun i hi => not_lt.mpr (hU i hi)

theorem bounds (h : Summable w) (hn : ∀ i, 0 ≤ w i) (U : Set ι)
    (tail : Tail w (fun i => i ∉ U) B)
    {a b : ℝ} (hp : 0 < a) (hU : ∀ i ∈ U, a ≤ w i ∧ w i ≤ b) :
    U.Finite ∧ (U.ncard:ℝ)*a ≤ ∑' i, w i ∧ (∑' i, w i) ≤ (U.ncard:ℝ)*b + B := by
  classical
  have hu := finite h U a hp (fun i hi => (hU i hi).1)
  have h0 : ∀ i ∉ hu.toFinset, (if i ∈ U then b else 0) = 0 := fun i hi =>
    ite_eq_right (fun e => hi (hu.mem_toFinset.mpr e))
  have hs : Summable (fun i => if i ∈ U then b else 0) :=
    summable_of_ne_finset_zero (f := fun i => if i ∈ U then b else 0) h0
  obtain ⟨g,hg,ng,bg,eg⟩ := tail
  refine ⟨hu,?_,?_⟩
  · refine le_trans ?_ (h.sum_le_tsum hu.toFinset (fun i _ => hn i))
    rw [ncard_eq_toFinset_card U hu,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => (hU i (hu.mem_toFinset.mp hi)).1
  · refine (h.tsum_le_tsum (fun i => ?_) (hs.add hg)).trans ?_
    · split
      · exact (hU i ‹_›).2.trans (le_add_of_nonneg_right (ng i))
      · simpa only [zero_add] using eg i ‹_›
    · rw [hs.tsum_add hg]
      refine add_le_add ?_ bg
      rw [tsum_eq_sum h0,ncard_eq_toFinset_card U hu,← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => le_of_eq (ite_eq_left (hu.mem_toFinset.mp hi))

end
end Theory.WindowCount
