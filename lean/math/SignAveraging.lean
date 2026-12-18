import math.HarmonicRounding

/-!
# From averages of bounded responses to projective locality

Only the two response functions need to be measurable for each fixed
direction. Integrate their products in a finite table and apply each
Bell functional inside the integral. The coefficient identity remains
a separate analytic input.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open MeasureTheory WernerLocality
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem average_local {m n : ℕ} {a : Fin m → Ω → ℝ} {b : Fin n → Ω → ℝ}
    (ma : ∀ i, Measurable (a i)) (mb : ∀ j, Measurable (b j))
    (ha : ∀ i z, |a i z| ≤ 1) (hb : ∀ j z, |b j z| ≤ 1) :
    Local (fun i j => ∫ z, a i z * b j z ∂μ) := by
  let T : Ω → Table m n := fun z i j => a i z * b j z
  have ht : Integrable T μ := by
    refine integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j => ?_
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' ((ma i).mul (mb j)).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    change ‖a i z * b j z‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (ha i z) (abs_nonneg _) (hb j z)
  have entry : (fun i j => ∫ z, a i z * b j z ∂μ) = ∫ z, T z ∂μ := by
    ext i j
    let row : Table m n →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.proj i
    let ev : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact (ev.comp row).integral_comp_comm ht
  rw [entry]
  refine (GrothendieckThree.dual _).mpr fun F hf => ?_
  let G := F.toContinuousLinearMap
  change G (∫ z, T z ∂μ) ≤ 1
  rw [← G.integral_comp_comm ht]
  have upper (z : Ω) : G (T z) ≤ 1 :=
    box hf (fun i => a i z) (fun j => b j z) (fun i => ha i z) (fun j => hb j z)
  have e := integral_mono (G.integrable_comp ht) (integrable_const (μ:=μ) (1:ℝ)) upper
  simpa only [integral_const,probReal_univ,one_smul] using e

theorem response_bound {r L : ℝ} (hr : 0 ≤ r) (c : Terms → ℝ)
    (margin : r + ∑ k, |c k| ≤ L) {f g : Dir → Ω → ℝ}
    (mf : ∀ x, Measurable (f x)) (mg : ∀ y, Measurable (g y))
    (hf : ∀ x z, |f x z| ≤ 1) (hg : ∀ y z, |g y z| ≤ 1)
    (identity : ∀ x y : Dir, (∫ z, f x z * g y z ∂μ) =
      L * dp x.val y.val + ∑ k, c k * P (degree k) (dp x.val y.val)) :
    ProjectorLocal (NoisyBell.state r) ∧ r ≤ projectiveVisibility := by
  apply transfer hr c margin
  intro m n a b
  have h := average_local (μ:=μ) (a:=fun i => f (a i)) (b:=fun j => g (b j))
    (fun i => mf _) (fun j => mg _) (fun i => hf _) (fun j => hg _)
  have eq : kernelTable L c a b = (fun i j => ∫ z, f (a i) z * g (b j) z ∂μ) := by
    ext i j
    simp only [kernelTable,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,identity]
    rfl
  rw [eq]
  exact h
end
end Theory.TangentScore
