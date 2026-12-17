import FromAxioms.TimeDisintegration

/-!
# An integrable majorant at arbitrary Euclidean times

Cauchy–Schwarz bounds products of unit spatial profiles by constants
independent of every time, including at coincidences. Restoring the
norms gives a common integrable majorant on a neighborhood of each
tuple of Schwartz tests.
-/
namespace FromAxioms.TimeFullBound
open Finset MeasureTheory Complex
open SectionDecay (Times Tests q tail budget)
open SliceField (field Profile)
open BulkState (state)
open BulkDistribution (cs)
open SmearFourth (Weak)
open TimeDisintegration (value)
noncomputable section
variable {k : ℕ} {t : ℝ} (ht : Weak t)

theorem unit (S : Finset (Fin k)) (m : ℕ) :
    ∃ C : ℝ, ∀ (s : Times k) (g : Fin k → Profile), (∀ i, ‖g i‖ = 1) →
      state ht (((∏ i ∈ S, field ht (s i) (g i))^m)^2) ≤ C := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    exact ⟨1,fun _ _ _ => by rw [prod_empty,one_pow,one_pow,BulkState.normalized]⟩
  | @insert i S hi ih =>
    obtain ⟨C,c⟩ := ih (m*2)
    refine ⟨Real.sqrt (SliceMoments.moment t 1 (m*2)*C),fun s g h => ?_⟩
    have b := SliceField.moment_bound ht (s i) (g i) (m*2)
    rw [h i] at b
    rw [prod_insert hi,← pow_mul,mul_pow]
    apply Real.le_sqrt_of_sq_le
    exact (cs ht _ _).trans (mul_le_mul b (c s g h) (BulkState.positive ht _)
      ((BulkState.positive ht _).trans b))

theorem multilinear (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Times k) (g : Fin k → Profile),
      |state ht (∏ i, field ht (s i) (g i))| ≤ C * ∏ i, ‖g i‖ := by
  obtain ⟨C,c⟩ := unit ht (univ : Finset (Fin k)) 1
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun s g => ?_⟩
  by_cases h : ∃ i, g i = 0
  · obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (show field ht (s i) (g i) = 0 by rw [hi,map_zero]),
      map_zero,abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
  push Not at h
  let u := fun i => ‖g i‖⁻¹ • g i
  have d (i) : ‖u i‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (h i)
  have a := c s u d
  rw [pow_one] at a
  have b : |state ht (∏ i, field ht (s i) (u i))| ≤ Real.sqrt C := by
    have m := cs ht (∏ i, field ht (s i) (u i)) 1
    rw [mul_one,one_pow,BulkState.normalized,mul_one] at m
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact m.trans a)
  have e (i) : field ht (s i) (g i) = ‖g i‖ • field ht (s i) (u i) := by
    rw [← map_smul]
    exact congrArg (field ht (s i)) (smul_inv_smul₀ (norm_ne_zero_iff.mpr (h i)) (g i)).symm
  simp_rw [e]
  have p : 0 ≤ ∏ i, ‖g i‖ := prod_nonneg fun i _ => norm_nonneg (g i)
  rw [Finset.prod_smul,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg p,mul_comm]
  exact mul_le_mul_of_nonneg_right b p

theorem major (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Tests k) (s : Times k),
      ‖value ht F 1 s‖ ≤ tail s * (C * budget (k+1) F) := by
  obtain ⟨C,h,a⟩ := multilinear ht k
  refine ⟨C,h,fun F s => ?_⟩
  rw [value,one_mul,norm_real,Real.norm_eq_abs]
  refine (a s (fun i => (q s F i).val)).trans ?_
  change C * ∏ i, ‖q s F i‖ ≤ _
  rw [tail,le_inv_mul_iff₀ (by positivity),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (SectionDecay.product _ _ _) h

theorem integrable (F : Tests k) : Integrable (value ht F 1) volume := by
  obtain ⟨C,_,h⟩ := major ht k
  have v : Continuous (value ht F 1) :=
    continuous_ofReal.comp (TimeDisintegration.continuous ht F univ 1)
  exact (SectionDecay.integrable.mul_const _).mono' v.aestronglyMeasurable
    (ae_of_all _ (h F))

end
end FromAxioms.TimeFullBound
