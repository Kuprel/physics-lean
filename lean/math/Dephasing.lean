import math.QuantumPinsker
import math.Thermal

/-!
# The information in off-diagonal entries

For a finite density matrix, erasing the off-diagonal entries raises the
entropy by exactly the relative entropy to the resulting state. Any other
diagonal comparison costs that much plus the classical mismatch. The
formula also holds for zero populations and infinite divergence.
-/
namespace Theory.Dephasing
noncomputable section
open Matrix Real RelativeEntropy Shannon StrongSubadditivity TraceDistance
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
variable {ρ : Matrix ι ι ℂ}

def populations (ρ : M) (i : ι) := (ρ i i).re

def erase (ρ : M) := diagR (populations ρ)

omit [DecidableEq ι] [Fintype ι] in
theorem nonneg (hp : ρ.PosSemidef) (i : ι) : 0 ≤ populations ρ i :=
  (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1

omit [DecidableEq ι] in
theorem total (ht : ρ.trace = 1) : ∑ i, populations ρ i = 1 := by
  unfold populations
  rw [← Complex.re_sum, show ∑ i, ρ i i = 1 from ht, Complex.one_re]

omit [Fintype ι] in
theorem positive (hp : ρ.PosSemidef) : (erase ρ).PosSemidef :=
  real_diagonal_pos (nonneg hp)

theorem normalized (ht : ρ.trace = 1) : (erase ρ).trace = 1 := by
  rw [erase,diagR,trace_diagonal,← Complex.ofReal_sum,total ht,Complex.ofReal_one]

omit [DecidableEq ι] [Fintype ι] in
theorem entry (hp : ρ.PosSemidef) (i : ι) : (populations ρ i : ℂ) = ρ i i :=
  Complex.ext rfl (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).2

theorem zero_column (hp : ρ.PosSemidef) {j : ι} (hz : populations ρ j = 0) (i : ι) :
    ρ i j = 0 := by
  have h := (hp.dotProduct_mulVec_zero_iff (x := (Pi.single j 1))).mp (by
    rw [Pi.star_single,star_one,single_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply,
      ← entry hp j,hz,Complex.ofReal_zero,mul_zero])
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h i

theorem support_iff (hp : ρ.PosSemidef) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    Supported ρ (diagR q) ↔ ∀ i, q i = 0 → populations ρ i = 0 := by
  have pos : (diagR q).PosSemidef := real_diagonal_pos hq
  rw [supported_iff_kernel hp pos]
  constructor
  · intro h i hi
    have e := h (Pi.single i 1) (by simp [diagR,hi])
    rw [Matrix.mulVec_single_one] at e
    exact congrArg Complex.re (congrFun e i)
  · intro h v hv
    funext i
    apply Finset.sum_eq_zero
    intro j _
    have a := congrFun hv j
    rw [diagR,mulVec_diagonal,Pi.zero_apply] at a
    rcases mul_eq_zero.mp a with z|z
    · exact mul_eq_zero.mpr (Or.inl (zero_column hp (h j (Complex.ofReal_eq_zero.mp z)) i))
    · exact mul_eq_zero.mpr (Or.inr z)

theorem supported (hp : ρ.PosSemidef) : Supported ρ (erase ρ) :=
  (support_iff hp (nonneg hp)).mpr fun _ e => e

theorem entropy (k : ℝ) (hk : 0 < k) (hp : ρ.PosSemidef) :
    vonNeumann k (erase ρ) = shannon k (populations ρ) := by
  simpa [erase,diagR] using (vonNeumann_eq_diag_iff k hk (positive hp)).mpr
    (by simp [erase,diagR])

private theorem cross (ρ : M) (q : ι → ℝ) :
    (ρ * cfc log (diagR q)).trace.re = ∑ i, populations ρ i * log (q i) := by
  rw [PureSpectral.on_diagonal,trace,Complex.re_sum]
  simp [diagR,populations]

/-- The relative entropy of coherence is the entropy gained by dephasing. -/
theorem identity (hp : ρ.PosSemidef) :
    relativeEntropy ρ (erase ρ) = ↑(shannon 1 (populations ρ) - vonNeumann 1 ρ) := by
  rw [of_support (supported hp), EReal.coe_eq_coe_iff, Matrix.mul_sub,trace_sub,
    Complex.sub_re,erase,cross,shannon,vonNeumann]
  ring

/-- The full Pythagorean identity, with no full-rank assumption on q. -/
theorem chain (hp : ρ.PosSemidef) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    relativeEntropy ρ (diagR q) =
      ↑(shannon 1 (populations ρ) - vonNeumann 1 ρ) + relativeEntropy (erase ρ) (diagR q) := by
  have diag : populations (erase ρ) = populations ρ := by
    funext i
    simp [erase,diagR,populations]
  have equiv : Supported ρ (diagR q) ↔ Supported (erase ρ) (diagR q) := by
    rw [support_iff hp hq,support_iff (positive hp) hq,diag]
  by_cases h : Supported ρ (diagR q)
  · rw [of_support h,of_support (equiv.mp h),← EReal.coe_add,EReal.coe_eq_coe_iff,
      Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,
      cross,cross,diag]
    have e := entropy 1 one_pos hp
    unfold vonNeumann at e ⊢
    linarith only [e]
  rw [top_iff.mpr h,top_iff.mpr (mt equiv.mpr h),EReal.coe_add_top]

/-- Among all diagonal states, keeping the actual populations is optimal. -/
theorem least (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    IsLeast {d : EReal | ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      d = relativeEntropy ρ (diagR q)} ↑(shannon 1 (populations ρ) - vonNeumann 1 ρ) := by
  refine ⟨⟨_,nonneg hp,total ht,(identity hp).symm⟩,?_⟩
  rintro _ ⟨q,hq,tq,rfl⟩
  rw [chain hp hq]
  exact le_add_of_nonneg_right (RelativeEntropy.nonneg (positive hp) (real_diagonal_pos hq)
    (normalized ht) (by rw [diagR,trace_diagonal,← Complex.ofReal_sum,tq,Complex.ofReal_one]))

theorem stability (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    2 * distance hp (positive hp) ^ 2 ≤ shannon 1 (populations ρ) - vonNeumann 1 ρ :=
  EReal.coe_le_coe_iff.mp ((QuantumPinsker.pinsker hp (positive hp) ht (normalized ht)).trans_eq
    (identity hp))

open Thermal
variable [Nonempty ι]

/-- The quantum free-energy gap is the classical one plus the cost of
the off-diagonal terms. -/
theorem free_energy (E : ι → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (tr : ρ.trace = 1) :
    let p := populations ρ
    let q := gibbs E k T
    meanEnergy E p - meanEnergy E q - T * (vonNeumann k ρ - vonNeumann k (density E k T)) =
      k*T * (shannon 1 p - vonNeumann 1 ρ + ∑ i, p i * (log (p i) - log (q i))) := by
  intro p q
  have d : vonNeumann k (density E k T) = shannon k q := by
    simpa [density,q] using (vonNeumann_eq_diag_iff k hk (density_state E k T).1).mpr
      (by simp [density])
  have eq := classical_gap E p hk ht (total tr)
  dsimp only at eq
  unfold q
  rw [d,mul_add,← eq]
  unfold shannon vonNeumann
  ring

/-- The joint bound charges both changes of the measured probabilities
and the coherences lost in measuring them. -/
theorem joint_stability (E : ι → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (hp : ρ.PosSemidef) (tr : ρ.trace = 1) :
    let p := populations ρ
    let q := gibbs E k T
    2*k*T * (distance hp (positive hp) ^ 2 + ClassicalContinuity.variation p q ^ 2) ≤
      meanEnergy E p - meanEnergy E q - T * (vonNeumann k ρ - vonNeumann k (density E k T)) := by
  dsimp only
  rw [free_energy E hk ht tr]
  have v := FinitePinsker.pinsker (nonneg hp) (fun i => (gibbs_pos E k T i).le)
    (total tr) (gibbs_sum E k T) (fun i _ => gibbs_pos E k T i)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (stability hp tr) v) (mul_pos hk ht).le]

/-- At fixed readout probabilities, the diagonal state uniquely minimizes
relative entropy to the Gibbs state. The minimum is exactly the classical
free-energy excess divided by kT, including when some outcomes have zero mass. -/
theorem readout_minimum (E p : ι → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) :
    let q := gibbs E k T
    let cost : EReal := ↑((meanEnergy E p - meanEnergy E q -
      T * (shannon k p - shannon k q)) / (k*T))
    IsLeast {d : EReal | ∃ X : M, X.PosSemidef ∧ X.trace = 1 ∧ populations X = p ∧
      relativeEntropy X (density E k T) = d} cost ∧
    ∀ X : M, X.PosSemidef → X.trace = 1 → populations X = p →
      (relativeEntropy X (density E k T) = cost ↔ X = diagR p) := by
  intro q cost
  have g : vonNeumann k (density E k T) = shannon k q := by
    simpa [density,q] using (vonNeumann_eq_diag_iff k hk (density_state E k T).1).mpr
      (by simp [density])
  have key (X : M) (h : X.PosSemidef) (tr : X.trace = 1) (e : populations X = p) :
      cost ≤ relativeEntropy X (density E k T) ∧
      (relativeEntropy X (density E k T) = cost ↔ X = diagR p) := by
    rw [free_energy_gap E hk ht h tr,g]
    change cost ≤ ↑((meanEnergy E (populations X) - meanEnergy E q -
      T * (vonNeumann k X - shannon k q)) / (k*T)) ∧ _
    have read : (fun i => (X i i).re) = p := e
    have diag : diagonal (fun i => X i i) = diagR p := by
      rw [← e,diagR]
      exact congrArg diagonal (funext (entry h)).symm
    have iff := vonNeumann_eq_diag_iff k hk h
    have le := vonNeumann_le_diag k hk h
    rw [read, diag] at iff
    rw [read] at le
    unfold cost q
    rw [e,read,EReal.coe_le_coe_iff,EReal.coe_eq_coe_iff]
    constructor
    · exact div_le_div_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) ht.le) _) (mul_pos hk ht).le
    · rw [div_left_inj₀ (mul_pos hk ht).ne',sub_right_inj,mul_right_inj' ht.ne',
        sub_left_inj]
      exact iff
  have pos : (diagR p).PosSemidef := real_diagonal_pos hp
  have tr : (diagR p).trace = 1 := by
    rw [diagR,trace_diagonal,← Complex.ofReal_sum,one,Complex.ofReal_one]
  have e : populations (diagR p) = p := by ext i; simp [populations,diagR]
  refine ⟨⟨⟨_, pos, tr, e, (key _ pos tr e).2.mpr rfl⟩, ?_⟩,
    fun X h t w => (key X h t w).2⟩
  rintro _ ⟨X, h, t, w, rfl⟩
  exact (key X h t w).1

end
end Theory.Dephasing
