import FromAxioms.StrongSubadditivity

/-!
# Information lost by discarding a subsystem

For a state on A × (B × C), subtracting the mutual information of A
and B from that of A and BC gives the conditional mutual information
of A and C given B. Strong subadditivity says this loss is nonnegative.
-/

namespace FromAxioms.ConditionalInformation

open Matrix Composite Shannon StrongSubadditivity
open scoped ComplexOrder
noncomputable section

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- Mutual information I(A : B), with entropy scale k. -/
def mutualInformation (k : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) - vonNeumann k ρ

theorem mutual_nonneg (k : ℝ) (hk : 0 < k) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (ha : ρ.trace = 1) : 0 ≤ mutualInformation k ρ :=
  sub_nonneg.mpr (vonNeumann_subadd k hk hρ ha)

/-- I(A : C | B) from the AB, BC and B reductions and the full state. -/
def conditionalMutualInformation (k : ℝ) (ρ : Matrix (A × B × C) (A × B × C) ℂ) : ℝ :=
  vonNeumann k (discardC ρ) + vonNeumann k (ptraceA ρ) -
    (vonNeumann k ρ + vonNeumann k (ptraceB (ptraceA ρ)))

variable {ρ : Matrix (A × B × C) (A × B × C) ℂ}

theorem conditional_nonneg (k : ℝ) (hk : 0 ≤ k) (hρ : ρ.PosSemidef) :
    0 ≤ conditionalMutualInformation k ρ :=
  sub_nonneg.mpr (strong_subadditivity k hk hρ)

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem discard_twice (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    ptraceB (discardC ρ) = ptraceB ρ := by
  ext i j
  simp only [discardC, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    Fintype.sum_prod_type]

/-- Chain rule I(A : BC) = I(A : B) + I(A : C | B). -/
theorem chain_rule (k : ℝ) (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    mutualInformation k ρ =
      mutualInformation k (discardC ρ) + conditionalMutualInformation k ρ := by
  unfold mutualInformation conditionalMutualInformation
  rw [discard_twice, discardC_commute]
  ring

/-- Discarding C cannot increase the information shared with A. -/
theorem discard_le (k : ℝ) (hk : 0 ≤ k) (hρ : ρ.PosSemidef) :
    mutualInformation k (discardC ρ) ≤ mutualInformation k ρ := by
  rw [chain_rule k ρ]
  exact le_add_of_nonneg_right (conditional_nonneg k hk hρ)

theorem discard_eq_iff (k : ℝ) (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    mutualInformation k (discardC ρ) = mutualInformation k ρ ↔
      conditionalMutualInformation k ρ = 0 := by
  rw [chain_rule k ρ]
  exact eq_comm.trans add_eq_left

end
end FromAxioms.ConditionalInformation
