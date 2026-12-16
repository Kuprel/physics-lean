import FromAxioms.RootedCycles
import FromAxioms.TraceRecovery

/-!
# Page's formula for the mean entropy of a Haar subsystem

The cyclic count is divided by the Haar moment normalization. The resulting
finite sum of rational sequences has an exact entropy recovery limit. This
gives the expectation for arbitrary finite nonempty index types.
-/
namespace FromAxioms.PageMean
open Finset PairBlocks CycleWeights TraceRecovery HaarWick RootedCycles
noncomputable section

theorem rising (d k : ℕ) :
    normalizer d (k+1) = (k.factorial:ℂ) * d * P d k := by
  have e : d.ascFactorial (k+1) = d * (d+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range,prod_range_succ']
    simp only [Nat.add_zero]
    rw [mul_comm]
    congr 1
    exact prod_congr rfl fun i _ => by omega
  rw [Nat.ascFactorial_eq_factorial_mul_choose,add_comm d k,Nat.choose_symm_add] at e
  simp only [normalizer,P,Complex.ofReal_natCast]
  rw [Nat.ascFactorial_eq_prod_range] at e
  rw [mul_comm (k.factorial:ℂ),mul_assoc]
  exact_mod_cast e

theorem block_zero (d q j : ℕ) (h : d < j) : blockFactor d q j = 0 := by
  have z : factors d true j = 0 := by
    exact prod_eq_zero (mem_range.mpr h) (by simp)
  rw [blockFactor,z,zero_mul]

theorem block (d k j : ℕ) (hd : j ≤ d) (hk : j ≤ k) :
    blockFactor d (k+1) j = (k.factorial:ℂ) * d * P (d-j) k := by
  induction j with
  | zero => simpa [blockFactor,factors,normalizer] using rising d k
  | succ j ih =>
    have e : blockFactor d (k+1) (j+1) * (d + ((k-j:ℕ):ℂ)) =
        blockFactor d (k+1) j * (d-j:ℂ) := by
      simp only [blockFactor,factors, Nat.add_sub_add_right,
        show k+1-j = k-j+1 by omega, prod_range_succ, if_true,
        Bool.false_eq_true, if_false]
      ring
    rw [ih (by omega) (by omega),show d-j = (d-(j+1))+1 by omega,P_step] at e
    have hz : (d:ℂ) + (k-j:ℕ) ≠ 0 := by exact_mod_cast (show d+(k-j) ≠ 0 by omega)
    apply mul_right_cancel₀ hz
    rw [e]
    push_cast [Nat.cast_sub (show j ≤ k by omega),Nat.cast_sub hd]
    have hn : (d:ℂ) - (j+1) + 1 ≠ 0 := by
      rw [show (d:ℂ) - (j+1) + 1 = d-j by ring]
      exact sub_ne_zero.mpr (by exact_mod_cast (show d ≠ j by omega))
    field_simp
    ring

theorem normalized_term (m n k j : ℕ) (hn : m ≤ n) (hj : j ≤ m) :
    (k.choose j:ℂ) * coefficient m n (k+1) j =
    k.factorial * normalizer (m*n) (k+1) * (contribution m n j k:ℂ) := by
  rw [contribution_eq]
  by_cases h : j ≤ k
  · rw [coefficient,block m k j hj h,block n k j (hj.trans hn) h,rising,base]
    have nz : (P (m*n) k : ℂ) ≠ 0 := by exact_mod_cast (P_pos (m*n) k).ne'
    push_cast [Nat.cast_sub (show j ≤ k+1 by omega)]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (show k < j by omega)]

open HaarEntropy Matrix MeasureTheory Shannon PageMoments
variable {M I : Type} [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq I]
  [Nonempty M] [Nonempty I]

theorem traces (h : Fintype.card M ≤ Fintype.card I) (k : ℕ) :
    (∫ z, ((state z ^ (k+1)).trace).re ∂haar M I) =
      TraceRecovery.sequence (Fintype.card M) (Fintype.card I) k := by
  apply PagePairings.real_power
  apply mul_left_cancel₀ (show (k.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _)
  rw [RootedCycles.count,TraceRecovery.sequence,Complex.ofReal_sum,← mul_assoc,mul_sum]
  let m := Fintype.card M
  let n := Fintype.card I
  let f := fun j => (k.choose j:ℂ) * coefficient m n (k+1) j
  have left : ∑ j ∈ range (k+1), f j = ∑ j ∈ range (max k m + 1), f j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have t : k < j := by simp at hj; omega
    simp [f,Nat.choose_eq_zero_of_lt t]
  have right : ∑ j ∈ range (m+1), f j = ∑ j ∈ range (max k m + 1), f j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have t : m < j := by simp at hj; omega
    simp [f,coefficient,block_zero m _ j t]
  exact left.trans (right.symm.trans (sum_congr rfl fun j hj =>
    normalized_term m n k j h (Nat.lt_succ_iff.mp (mem_range.mp hj))))

/-- Page's formula, in nats, with no hypothesis about the moments. -/
theorem page_mean (h : Fintype.card M ≤ Fintype.card I) :
    (∫ z, subsystem M I z ∂haar M I) =
      (∑ a ∈ Ico (Fintype.card I + 1) (Fintype.card M * Fintype.card I + 1),
        1 / (a:ℝ)) - ((Fintype.card M:ℝ) - 1)/(2*Fintype.card I) := by
  by_cases hm : Fintype.card M = 1
  · have hz : subsystem M I =ᵐ[haar M I] (fun _ => (0:ℝ)) := by
      filter_upwards [on_sphere M I] with z hz
      have r := EntropyContinuity.entropy_range (state_pos z) (normalized z hz)
      rw [subsystem_eq]
      exact le_antisymm (by simpa [hm] using r.2) r.1
    rw [integral_congr_ae hz]
    simp [hm]
  have e (z : Space M I) : subsystem M I z = ∑ j, Real.negMulLog (spectrum z j) := by
    rw [subsystem_eq,vonNeumann_eq_shannon _ (state_pos z),EntropySplitting.entropy_sum]
    rfl
  have he : Integrable (subsystem M I) (haar M I) := by
    refine (integrable_const (Real.log (Fintype.card M))).mono'
      (subsystem_measurable M I).aestronglyMeasurable ?_
    filter_upwards [on_sphere M I] with z hz
    have r := EntropyContinuity.entropy_range (state_pos z) (normalized z hz)
    rw [subsystem_eq,Real.norm_eq_abs,abs_of_nonneg r.1]
    exact r.2
  rw [show subsystem M I = _ from funext e] at he ⊢
  apply MomentEntropy.mean spectrum _ power_integrable he
  · simp_rw [power_eq,traces h]
    have mp := Fintype.card_pos (α := M)
    exact recovery _ _ (by omega) h
  filter_upwards [on_sphere M I] with z hz
  exact (unit_spectrum z hz).1

end
end FromAxioms.PageMean
