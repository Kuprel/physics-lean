import math.GaussianCompactness
import physics.GaussianRadii

/-! # The unique maximum of enclosed Gaussian mass divided by radius -/
namespace Theory.GaussianRadii
open Real Set MeasureTheory
noncomputable section

def peak := root.exists.choose
theorem peak_spec : 0 < peak ∧ balance peak = 0 := root.exists.choose_spec

theorem bracket : 1 < peak ∧ peak < 3 := by
  obtain ⟨hp,he⟩ := peak_spec
  have h : 1 < peak := lt_of_not_ge fun h => (before hp h).ne' he
  refine ⟨h,lt_of_not_ge fun hn => ?_⟩
  have ho := falling.antitoneOn (show (3:ℝ) ∈ Ici 1 by norm_num) h.le hn
  linarith [after]

theorem maximum {x : ℝ} (hp : 0 < x) : ratio x ≤ ratio peak := by
  have h := bracket.1
  have e := peak_spec.2
  rcases le_total x peak with l|l
  · have hm : MonotoneOn ratio (Ioc 0 peak) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
        (fun t ht => (ratio_derivative ht.1).continuousAt.continuousWithinAt)
      · rw [interior_Ioc]
        exact fun t ht => (ratio_derivative ht.1).differentiableAt.differentiableWithinAt
      rw [interior_Ioc]
      intro t ht
      rw [(ratio_derivative ht.1).deriv]
      apply div_nonneg _ (sq_nonneg _)
      rcases le_total t 1 with r|r
      · exact (before ht.1 r).le
      · exact e ▸ falling.antitoneOn r h.le ht.2.le
    exact hm ⟨hp,l⟩ ⟨peak_spec.1,le_rfl⟩ l
  · have hm : AntitoneOn ratio (Ici peak) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t ht => (ratio_derivative (peak_spec.1.trans_le ht)).continuousAt.continuousWithinAt)
      · rw [interior_Ici]
        exact fun t ht => (ratio_derivative (peak_spec.1.trans ht)).differentiableAt.differentiableWithinAt
      rw [interior_Ici]
      intro t ht
      rw [(ratio_derivative (peak_spec.1.trans ht)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        ((falling.antitoneOn h.le (h.trans ht).le (le_of_lt ht)).trans_eq e) (sq_nonneg _)
    exact hm self_mem_Ici l l

theorem value : ratio peak = (4/√π) * (peak^2 * exp (-peak^2)) := by
  have e := sub_eq_zero.mp peak_spec.2
  rw [ratio,← e,mul_div_cancel_left₀ _ peak_spec.1.ne']
  rfl

end
end Theory.GaussianRadii
