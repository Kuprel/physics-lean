import FromAxioms.Holevo

/-!
# One readable bit with a maximally mixed mean

Two orthogonal qubit states of trace one resolve the identity. Measuring
in this pair reads the label with no error. The mean state, however, has
zero relative entropy to the maximally mixed reference.
-/

namespace FromAxioms.QubitReadout

open Matrix Real Shannon RelativeEntropy Holevo
open scoped ComplexOrder
noncomputable section

private theorem two_by_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    A * B + B * A = A.trace • B + B.trace • A +
      ((A * B).trace - A.trace * B.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

variable {ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}

theorem resolve_identity (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (ho : ρ 0 * ρ 1 = 0) : ∑ i, ρ i = 1 := by
  have h := congrArg Matrix.conjTranspose ho
  rw [conjTranspose_mul, (hρ 1).isHermitian.eq, (hρ 0).isHermitian.eq, conjTranspose_zero] at h
  have e := two_by_two (ρ 0) (ρ 1)
  rw [ho, h, ht, ht, trace_zero, zero_add, one_smul, one_smul, mul_one, zero_sub, neg_smul,
    one_smul, ← sub_eq_add_neg] at e
  rw [Fin.sum_univ_two, add_comm]
  exact sub_eq_zero.mp e.symm

/-- Any orthogonal pair of equiprobable qubit states attains the Holevo
bound. Its average is exactly the maximally mixed reference. -/
theorem orthogonal_pair (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    (ho : ρ 0 * ρ 1 = 0) :
    let p := Fano.uniform (Fin 2)
    let P := fun i => readout ρ (ρ i)
    average p ρ = equalLevels 2 ∧
    relativeEntropy (average p ρ) (equalLevels 2) = 0 ∧
    Fano.error p P id = 0 ∧ Fano.information p P = log 2 ∧ chi p ρ = log 2 := by
  have hs := resolve_identity hρ ht ho
  let p := Fano.uniform (Fin 2)
  let P := fun i => readout ρ (ρ i)
  have hm : average p ρ = equalLevels 2 := by
    unfold average p Fano.uniform
    rw [← Finset.smul_sum, hs, Fintype.card_fin]
    ext i j
    simp [equalLevels, Complex.real_smul]
  have hw : 0 < Fintype.card (Fin 2) := by simp
  have hh i := measurement_odds (ρ i) (hρ i) (ht i) ρ hρ hs
  have he : Fano.error p P id = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i hi => ?_
    have hn : i ≠ j := (Finset.mem_erase.mp hi).1
    suffices P i j = 0 by rw [this, mul_zero]
    unfold P readout
    fin_cases i <;> fin_cases j <;> simp at hn ⊢
    · rw [ho, trace_zero, Complex.zero_re]
    · rw [trace_mul_comm, ho, trace_zero, Complex.zero_re]
  have hi : Fano.information p P = log 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      Fano.perfect_readout (P := P) hw (fun i => (hh i).1) (fun i => (hh i).2) id he
  refine ⟨hm, by rw [hm, RelativeEntropy.self], he, hi, le_antisymm ?_ ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      chi_le_log Fano.uniform_nonneg (Fano.uniform_sum hw) hρ ht
  · exact hi.symm.le.trans (holevo Fano.uniform_nonneg hρ hρ hs)

end
end FromAxioms.QubitReadout
