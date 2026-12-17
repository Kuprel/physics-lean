import FromAxioms.StripTransforms
import FromAxioms.WeylVacuum

/-!
# Strip rigidity

A bounded holomorphic function with purely imaginary values on one
edge and real values on the other vanishes. Its square is real on
both edges. Apply the maximum modulus principle to exponentials of
that square, for both signs of the frequency.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open ModularStrip

private theorem connected : IsPreconnected inside :=
  ((convex_Ioo (0:ℝ) 1).linear_preimage reLm).isPreconnected

private theorem constant_edges {F : ℂ → ℂ} (h : Regular F)
    (l : ∀ t, (F (edge t)).im = 0) (r : ∀ t, (F (1+edge t)).im = 0) :
    F (edge 0) = F (1+edge 0) := by
  let G (a : ℝ) (z : ℂ) := exp (a * I * F z)
  have reg (a : ℝ) : Regular (G a) := by
    simpa only [zero_add,G] using WeylVacuum.exp_shift (StripTransforms.mul h (a * I)) 0
  have le (a : ℝ) (z : ℂ) (hz : z ∈ strip) : ‖G a z‖ ≤ 1 := by
    refine (reg a).estimate zero_lt_one (fun t => ?_) (fun t => ?_) z hz
    · simp [G,norm_exp,mul_re,l]
    simp [G,norm_exp,mul_re,r]
  have eq (a : ℝ) (z : ℂ) (hz : z ∈ strip) : ‖G a z‖ = 1 := by
    have k : G (-a) z * G a z = 1 := by
      simp [G,← exp_add]
    exact le_antisymm (le a z hz) (calc
      1 = ‖G (-a) z‖ * ‖G a z‖ := by rw [← norm_mul,k,norm_one]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (le (-a) z hz))
  have same (a : ℝ) : G a (edge 0) = G a (1+edge 0) := by
    have mid : (1/2:ℂ) ∈ inside := by
      change (1/2:ℂ).re ∈ Ioo (0:ℝ) 1
      norm_num
    have k := eqOn_closure_of_isPreconnected_of_isMaxOn_norm connected opened (reg a).hol mid
      (fun z hz => by
        change ‖G a z‖ ≤ ‖G a (1/2)‖
        rw [eq a _ (subset mid)]
        exact le a z (subset hz))
    rw [cl] at k
    exact (k (left_mem 0)).trans (k (right_mem 0)).symm
  let b := (F (edge 0)).re - (F (1+edge 0)).re
  have j : F (edge 0) - F (1+edge 0) = b := by apply Complex.ext <;> simp [l,r,b]
  by_contra ne
  have nb : b ≠ 0 := by
    intro e
    exact ne (sub_eq_zero.mp (by rw [j,e,ofReal_zero]))
  have key : exp ((π/b:ℝ) * I * (F (edge 0)-F (1+edge 0))) = 1 := by
    rw [mul_sub,exp_sub,div_eq_one_iff_eq (exp_ne_zero _)]
    exact same (π/b)
  have nb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr nb
  rw [j,ofReal_div,show (π:ℂ)/b*I*b = π*I by field_simp,exp_pi_mul_I] at key
  norm_num at key

theorem rigidity {H : ℂ → ℂ} (h : Regular H)
    (l : ∀ t, (H (edge t)).re = 0) (r : ∀ t, (H (1+edge t)).im = 0) :
    H (edge 0) = 0 := by
  obtain ⟨C,k⟩ := h.bound
  have reg : Regular (fun z => H z * H z) := by
    refine ⟨⟨h.hol.differentiableOn.mul h.hol.differentiableOn,
      h.hol.continuousOn.mul h.hol.continuousOn⟩, C*C, fun z hz => ?_⟩
    rw [norm_mul]
    exact mul_self_le_mul_self (norm_nonneg _) (k z hz)
  have e := congrArg re (constant_edges reg
    (fun _ => by simp [mul_im,l]) (fun _ => by simp [mul_im,r]))
  simp only [mul_re,l,r,mul_zero,zero_sub,sub_zero] at e
  apply Complex.ext
  · exact l _
  simp only [zero_im]
  nlinarith [sq_nonneg (H (1+edge 0)).re]

end
end FromAxioms.LightFront
