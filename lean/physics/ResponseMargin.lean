import physics.SignAveraging

/-!
# Numeric endpoint of the response certificate

The estimates on the coefficients and the response integral are
hypotheses. This file checks the final arithmetic and the passage to
the physical visibility and order-three Grothendieck constant.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open MeasureTheory WernerLocality

def endpoint : ℝ := 691971423797253196237528 / 10^24

theorem improvement : 691955446332438414673519 / (10:ℝ)^24 < endpoint := by
  norm_num [endpoint]

theorem reciprocal : 1 / endpoint < (1445146383:ℝ)/10^9 := by
  norm_num [endpoint]

theorem certified_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ} (c : Terms → ℝ)
    (first : 691972637382990905317207 / (10:ℝ)^24 ≤ L)
    (residual : ∑ k, |c k| ≤ (878860435377978644 + 334725302331101035) / (10:ℝ)^24)
    {f g : Dir → Ω → ℝ}
    (mf : ∀ x, Measurable (f x)) (mg : ∀ y, Measurable (g y))
    (hf : ∀ x z, |f x z| ≤ 1) (hg : ∀ y z, |g y z| ≤ 1)
    (identity : ∀ x y : Dir, (∫ z, f x z * g y z ∂μ) =
      L * dp x.val y.val + ∑ k, c k * P (degree k) (dp x.val y.val)) :
    ProjectorLocal (NoisyBell.state endpoint) ∧ endpoint ≤ projectiveVisibility ∧
      K < (1445146383:ℝ)/10^9 := by
  have pos : 0 < endpoint := by norm_num [endpoint]
  have margin : endpoint + ∑ k, |c k| ≤ L := by
    refine (add_le_add le_rfl residual).trans (le_trans ?_ first)
    norm_num [endpoint]
  obtain ⟨locality,lower⟩ := response_bound pos.le c margin mf mg hf hg identity
  refine ⟨locality,lower,lt_of_le_of_lt ?_ reciprocal⟩
  rw [certified.1] at lower
  rw [le_div_iff₀ pos,mul_comm]
  exact (le_div_iff₀ (zero_lt_one.trans_le K_bounds.1)).mp lower
end
end Theory.TangentScore
