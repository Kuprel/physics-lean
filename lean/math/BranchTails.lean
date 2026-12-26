import math.BranchEntropy
import Mathlib.Analysis.Matrix.PosDef

/-!
# Min-entropy tails and weak entangling operations

Bound the total weight of low-entropy branches using the norm of the
unsplit amplitude matrix. Local unitaries preserve the norm, and each
perturbation of the identity decreases it by a controlled fraction.
-/

noncomputable section
namespace Theory.BranchEntropy.Tail

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
  [DecidableEq I] [DecidableEq J]

theorem gram_norm (T : Matrix I J ℂ) : ‖T * Tᴴ‖ = ‖T‖ ^ 2 := by
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
    l2_opNorm_conjTranspose_mul_self Tᴴ

theorem left_norm (T : Matrix I J ℂ) {U : Matrix I I ℂ} (h : Uᴴ * U = 1) :
    ‖U * T‖ = ‖T‖ := by
  have hh := l2_opNorm_conjTranspose_mul_self (U * T)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul,
    l2_opNorm_conjTranspose_mul_self] at hh
  nlinarith [norm_nonneg T, norm_nonneg (U * T)]

theorem right_norm (T : Matrix I J ℂ) {U : Matrix J J ℂ} (h : U * Uᴴ = 1) :
    ‖T * U‖ = ‖T‖ := by
  have hh := gram_norm (T * U)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, h, Matrix.one_mul,
    gram_norm] at hh
  nlinarith [norm_nonneg T, norm_nonneg (T * U)]

omit [DecidableEq J] in
theorem psd_norm_le_trace {T : Matrix I I ℂ} (h : T.PosSemidef) : ‖T‖ ≤ T.trace.re := by
  have hh := h.isHermitian
  conv_lhs => rw [hh.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hl : (hh.eigenvectorUnitary.val)ᴴ * hh.eigenvectorUnitary.val = 1 :=
    hh.eigenvectorUnitary.property.1
  rw [right_norm _ (by
    change hh.eigenvectorUnitary.valᴴ * (hh.eigenvectorUnitary.valᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose, hl]), left_norm _ hl, l2_opNorm_diagonal,
    hh.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => h.eigenvalues_nonneg i))).mpr
  intro i
  simp only [Function.comp_apply, Complex.norm_real,
    Real.norm_of_nonneg (h.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Born mass of the branches that miss the given entropy threshold in bits.
Zero-weight outcomes contribute nothing. -/
def failure (M : X → Matrix I J ℂ) (t : ℝ) : ℝ :=
  ∑ x, if minEntropy (background (M x)) < t then weight (M x) else 0

omit [DecidableEq J] in
theorem one_branch (M : Matrix I J ℂ) (t : ℝ) :
    ‖M * Mᴴ‖ ≤ (if minEntropy (background M) < t then weight M else 0) +
      weight M * (2 : ℝ) ^ (-t) := by
  have hu : ‖M * Mᴴ‖ ≤ weight M := psd_norm_le_trace (posSemidef_self_mul_conjTranspose M)
  have hw := (norm_nonneg _).trans hu
  by_cases hf : minEntropy (background M) < t
  · rw [ite_eq_left hf]
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right hf, zero_add]
  have hh : ‖background M‖ ≤ (2 : ℝ) ^ (-t) := by
    rcases (norm_nonneg (background M)).eq_or_lt with hz | hp
    · rw [← hz]; positivity
    apply (Real.logb_le_iff_le_rpow (by norm_num) hp).mp
    unfold minEntropy at hf
    linarith
  rcases hw.eq_or_lt with hz | hp
  · simpa [← hz] using hu
  rw [background, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hh
  exact (inv_mul_le_iff₀ hp).mp hh

omit [DecidableEq J] in
/-- A lower bound on the probability of missing t bits, after averaging over
all Born outcomes on B, from the unmeasured operator norm. -/
theorem failure_lower {K : Type*} [Fintype K] [DecidableEq K] (T : Matrix I K ℂ)
    (M : X → Matrix I J ℂ) (t : ℝ) (hn : ∑ x, weight (M x) = 1)
    (hblocks : T * Tᴴ = ∑ x, M x * (M x)ᴴ) :
    ‖T‖ ^ 2 - (2 : ℝ) ^ (-t) ≤ failure M t := by
  rw [sub_le_iff_le_add, ← gram_norm, hblocks]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun x _ => one_branch (M x) t)).trans_eq
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul, failure]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
/-- In particular the block identity is automatic for a pair of column indices. -/
theorem column_blocks (T : Matrix I (X × J) ℂ) :
    T * Tᴴ = ∑ x, (T.submatrix id (Prod.mk x)) * (T.submatrix id (Prod.mk x))ᴴ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

end Theory.BranchEntropy.Tail

namespace Theory.BranchEntropy.Tail

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A two-qubit gate W at the cut acts as the identity plus a sum of
16 terms L T R, with coefficients the entries of W - I. L and R are
local matrix units tensored with identities. The proof only needs them
to be contractions. -/
def SmallStep (δ : ℝ) (T T' : Matrix I J ℂ) : Prop :=
  ∃ (e : Fin 16 → ℂ) (L : Fin 16 → Matrix I I ℂ) (R : Fin 16 → Matrix J J ℂ),
    (∑ i, ‖e i‖) ≤ δ ∧ (∀ i, ‖L i‖ ≤ 1 ∧ ‖R i‖ ≤ 1) ∧
    T' - T = ∑ i, e i • (L i * T * R i)

theorem SmallStep.norm_lower {δ : ℝ} {T T' : Matrix I J ℂ} (h : SmallStep δ T T') :
    (1 - δ) * ‖T‖ ≤ ‖T'‖ := by
  obtain ⟨e, L, R, he, hlr, hdiff⟩ := h
  have ht (i : Fin 16) : ‖L i * T * R i‖ ≤ ‖T‖ := by
    apply (l2_opNorm_mul _ _).trans
    calc
      _ ≤ ‖L i * T‖ * 1 := mul_le_mul_of_nonneg_left (hlr i).2 (norm_nonneg _)
      _ ≤ ‖L i‖ * ‖T‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hlr i).1
  have hs : ‖T' - T‖ ≤ δ * ‖T‖ := by
    rw [hdiff]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, ‖e i‖ * ‖T‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  rw [norm_sub_rev] at hs
  linarith [norm_sub_norm_le T T']

/-- Coefficient matrices from a normalized product input by local unitaries
on either side and exactly g small crossing gates. -/
inductive History (δ : ℝ) : ℕ → Matrix I J ℂ → Prop where
  | start {T : Matrix I J ℂ} (hw : weight T = 1) (hr : T.rank ≤ 1) : History δ 0 T
  | left {g : ℕ} {T : Matrix I J ℂ} {U : Matrix I I ℂ} (h : History δ g T)
      (hu : Uᴴ * U = 1) : History δ g (U * T)
  | right {g : ℕ} {T : Matrix I J ℂ} {U : Matrix J J ℂ} (h : History δ g T)
      (hu : U * Uᴴ = 1) : History δ g (T * U)
  | step {g : ℕ} {T T' : Matrix I J ℂ} (h : History δ g T)
      (hc : SmallStep δ T T') : History δ (g + 1) T'

theorem History.norm_lower {δ : ℝ} {g : ℕ} {T : Matrix I J ℂ} (h : History δ g T)
    (hd : δ ≤ 1) : (1 - δ) ^ g ≤ ‖T‖ := by
  induction h with
  | @start T hw hr =>
    have hb : weight T ≤ (↑(T * Tᴴ).rank : ℝ) * ‖T * Tᴴ‖ :=
      trace_le_rank_mul_norm _ (posSemidef_self_mul_conjTranspose T).isHermitian
    have hr' : ((T * Tᴴ).rank : ℝ) ≤ 1 := by
      exact_mod_cast (rank_mul_le_left _ _).trans hr
    have ht := hb.trans (mul_le_of_le_one_left (norm_nonneg _) hr')
    rw [hw, gram_norm] at ht
    rw [pow_zero]
    nlinarith [norm_nonneg T]
  | left _ hu ih => rwa [left_norm _ hu]
  | right _ hu ih => rwa [right_norm _ hu]
  | step _ hc ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd)).trans hc.norm_lower

/-- The permitted sum of absolute entrywise errors in each crossing gate. -/
def radius (c : ℝ) (d : ℕ) := 1 - (2 : ℝ) ^ (-c / (4 * d))

theorem radius_pos {c : ℝ} {d : ℕ} (hc : 0 < c) (hd : 0 < d) : 0 < radius c d := by
  unfold radius
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)))

theorem History.square_lower {c : ℝ} {b d g : ℕ} {T : Matrix I J ℂ}
    (h : History (radius c d) g T) (hc : 0 < c) (hd : 0 < d) (hg : g ≤ d * b) :
    (2 : ℝ) ^ (-(c * b) / 2) ≤ ‖T‖ ^ 2 := by
  have hu : radius c d ≤ 1 := by unfold radius; exact sub_le_self _ (by positivity)
  have hlo := h.norm_lower hu
  have hl : 0 ≤ 1 - radius c d := sub_nonneg.mpr hu
  have hup : 1 - radius c d ≤ 1 := sub_le_self _ (radius_pos hc hd).le
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg hl g) hlo 2)
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg hl (d * b)) (pow_le_pow_of_le_one hl hup hg) 2)
  rw [radius, sub_sub_cancel, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_eq
  congr 1
  push_cast
  have hdp : (0 : ℝ) < d := by positivity
  field_simp
  ring

/-- On the small-gate event the total Born weight of outcomes violating the
entropy bound is at least half of 2^(-cb/2), whenever cb ≥ 2. -/
theorem rare_failure {c : ℝ} {b d g : ℕ} {T : Matrix I J ℂ}
    (h : History (radius c d) g T) (hc : 0 < c) (hd : 0 < d) (hg : g ≤ d * b)
    (hb : 2 ≤ c * b) {X K : Type*} [Fintype X] [Fintype K]
    (M : X → Matrix I K ℂ) (hn : ∑ x, weight (M x) = 1)
    (hblocks : T * Tᴴ = ∑ x, M x * (M x)ᴴ) :
    (1 / 2) * (2 : ℝ) ^ (-(c * b) / 2) ≤ failure M (c * b) := by
  have hl := h.square_lower hc hd hg
  have hu : (2 : ℝ) ^ (-(c * b) / 2) ≤ 1 / 2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(c * b) / 2 ≤ -1 by linarith)).trans
    norm_num
  have he : (2 : ℝ) ^ (-(c * b)) =
      (2 : ℝ) ^ (-(c * b) / 2) * (2 : ℝ) ^ (-(c * b) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves]
  apply le_trans _ (failure_lower T M (c * b) hn hblocks)
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 2 ^ (-(c * b) / 2))]

end Theory.BranchEntropy.Tail
