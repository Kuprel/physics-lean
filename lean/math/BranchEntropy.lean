import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Min-entropy after postselection

An arbitrary rectangular matrix of amplitudes gives a Born weight and a
normalized reduced state on every positive-weight branch. The column count
and the actual rank give separate bounds in bits.
-/

noncomputable section
namespace Theory.BranchEntropy

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The squared norm of the unnormalized branch after measuring B. -/
def weight (M : Matrix I J ℂ) : ℝ := (M * Mᴴ).trace.re

/-- The reduced state on A, normalized by the branch weight.
Only positive-weight branches enter the probability statement. -/
def background (M : Matrix I J ℂ) : Matrix I I ℂ := (weight M)⁻¹ • (M * Mᴴ)

/-- The non-smooth quantum min-entropy in bits. The norm is the Euclidean operator norm. -/
def minEntropy [DecidableEq I] (ρ : Matrix I I ℂ) : ℝ := -Real.logb 2 ‖ρ‖

theorem weight_eq (M : Matrix I J ℂ) :
    weight M = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp [weight, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem background_apply (M : Matrix I J ℂ) (i i' : I) :
    background M i i' = (weight M)⁻¹ • ∑ j, M i j * star (M i' j) := by
  simp [background, Matrix.mul_apply]

theorem background_psd (M : Matrix I J ℂ) : (background M).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose M
  exact h.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1)

theorem background_trace (M : Matrix I J ℂ) (hw : 0 < weight M) :
    (background M).trace = 1 := by
  have him := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose M).trace_nonneg).2
  rw [background, trace_smul]
  apply Complex.ext
  · simpa [weight] using inv_mul_cancel₀ hw.ne'
  · simp [← him]

variable [DecidableEq I] [DecidableEq J]

private theorem diagonal_le (T : Matrix J J ℂ) (j : J) : (T j j).re ≤ ‖T‖ := by
  let v : EuclideanSpace ℂ J := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le _ j).trans (T.l2_opNorm_mulVec v.ofLp)
  change ‖(T *ᵥ v.ofLp) j‖ ≤ ‖T‖ * ‖v‖ at h
  refine (Complex.re_le_norm _).trans ?_
  simpa [v, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col] using h

/-- Bound the trace on the *column* space. The two Gram matrices have equal norm. -/
theorem weight_le (M : Matrix I J ℂ) :
    weight M ≤ (Fintype.card J : ℝ) * ‖M * Mᴴ‖ := by
  have heq : ‖Mᴴ * M‖ = ‖M * Mᴴ‖ := by
    have h := l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
    exact (l2_opNorm_conjTranspose_mul_self M).trans h.symm
  rw [weight, trace_mul_comm, ← heq, Matrix.trace, Complex.re_sum]
  calc
    _ ≤ ∑ _ : J, ‖Mᴴ * M‖ := Finset.sum_le_sum fun j _ => diagonal_le (Mᴴ * M) j
    _ = _ := by simp

theorem norm_background_lower (M : Matrix I J ℂ) (hw : 0 < weight M)
    (hj : 0 < Fintype.card J) :
    (Fintype.card J : ℝ)⁻¹ ≤ ‖background M‖ := by
  rw [inv_le_iff_one_le_mul₀' (by exact_mod_cast hj), background, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
  calc
    (1 : ℝ) = (weight M)⁻¹ * weight M := (inv_mul_cancel₀ hw.ne').symm
    _ ≤ (weight M)⁻¹ * ((Fintype.card J : ℝ) * ‖M * Mᴴ‖) :=
      mul_le_mul_of_nonneg_left (weight_le M) (by positivity)
    _ = _ := by ring

/-- A subsystem purified by q qubits has min-entropy at most q. -/
theorem entropy_le_qubits (M : Matrix I J ℂ) (hw : 0 < weight M) (q : ℕ)
    (hdim : Fintype.card J = 2 ^ q) : minEntropy (background M) ≤ q := by
  have hn := norm_background_lower M hw (by rw [hdim]; positivity)
  rw [hdim] at hn
  push_cast at hn
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  unfold minEntropy
  linarith

end Theory.BranchEntropy

namespace Theory.BranchEntropy

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Only nonzero eigenvalues contribute to the trace. -/
theorem trace_le_rank_mul_norm (T : Matrix I I ℂ) (h : T.IsHermitian) :
    T.trace.re ≤ (T.rank : ℝ) * ‖T‖ := by
  cases isEmpty_or_nonempty I with
  | inl hI => simp [Matrix.trace]; positivity
  | inr hI =>
    have he (i : I) : h.eigenvalues i ≤ ‖T‖ :=
      (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i))
    rw [h.trace_eq_sum_eigenvalues, Complex.re_sum, h.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    rw [← Finset.sum_filter_ne_zero]
    exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)

/-- Postselection of positive weight on a branch of matrix rank at most
`2 ^ q` leaves at most `q` bits of min-entropy, regardless of the ambient dimensions. -/
theorem entropy_le_of_rank (M : Matrix I J ℂ) (hw : 0 < weight M) (q : ℕ)
    (hr : M.rank ≤ 2 ^ q) : minEntropy (background M) ≤ q := by
  have hw' : weight M ≤ (2 : ℝ) ^ q * ‖M * Mᴴ‖ := by
    have h := trace_le_rank_mul_norm _ (posSemidef_self_mul_conjTranspose M).isHermitian
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (rank_mul_le_left M Mᴴ).trans hr)
      (norm_nonneg _)
  have hn : ((2 : ℝ) ^ q)⁻¹ ≤ ‖background M‖ := by
    rw [inv_le_iff_one_le_mul₀' (by positivity), background, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    calc
      (1 : ℝ) = (weight M)⁻¹ * weight M := (inv_mul_cancel₀ hw.ne').symm
      _ ≤ (weight M)⁻¹ * ((2 : ℝ) ^ q * ‖M * Mᴴ‖) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  unfold minEntropy
  linarith

end Theory.BranchEntropy

namespace Theory.BranchEntropy
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- The intrinsic rank bound, without rounding to an integer number of bits. -/
theorem entropy_le_log_rank (M : Matrix I J ℂ) (hw : 0 < weight M) :
    minEntropy (background M) ≤ Real.logb 2 M.rank := by
  have le : weight M ≤ (M.rank : ℝ) * ‖M * Mᴴ‖ :=
    (trace_le_rank_mul_norm _ (posSemidef_self_mul_conjTranspose M).isHermitian).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast rank_mul_le_left M Mᴴ) (norm_nonneg _))
  have hr : 0 < (M.rank : ℝ) :=
    pos_of_mul_pos_left (hw.trans_le le) (norm_nonneg _)
  have hn : (M.rank : ℝ)⁻¹ ≤ ‖background M‖ := by
    rw [inv_le_iff_one_le_mul₀' hr, background, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    calc
      (1 : ℝ) = (weight M)⁻¹ * weight M := (inv_mul_cancel₀ hw.ne').symm
      _ ≤ (weight M)⁻¹ * (M.rank * ‖M * Mᴴ‖) := mul_le_mul_of_nonneg_left le (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn
  rw [Real.logb_inv] at h
  exact neg_le.mp h

end Theory.BranchEntropy
