import math.SignAveraging
import physics.HarmonicRounding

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
