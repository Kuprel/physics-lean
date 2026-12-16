import FromAxioms.Thermal

/-! # Occupation from the grand canonical partition function

A mode's unnormalized weight at particle number n is z^n, where
z = exp(−β(E−μ)). Only n = 0,1 occur for a fermion.
-/
namespace FromAxioms.GrandCanonical
open Real
noncomputable section

def activity (β E μ : ℝ) := exp (-(β * (E-μ)))

theorem convergence {β : ℝ} (hβ : 0 < β) (E μ : ℝ) :
    (Summable fun n : ℕ => activity β E μ ^ n) ↔ μ < E := by
  rw [summable_geometric_iff_norm_lt_one,activity,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    exp_lt_one_iff,neg_lt_zero,mul_pos_iff_of_pos_left hβ,sub_pos]

theorem ground_mode {ι : Type*} (E : ι → ℝ) (g : ι) (hg : ∀ i, E g ≤ E i)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (∀ i, Summable fun n : ℕ => activity β (E i) μ ^ n) ↔ μ < E g := by
  simp_rw [convergence hβ]
  exact ⟨fun h => h g, fun h i => h.trans_le (hg i)⟩

theorem boson {β E μ : ℝ} (hβ : 0 < β) (hμ : μ < E) :
    let z := activity β E μ
    let Z := ∑' n : ℕ, z ^ n
    Z = (1-z)⁻¹ ∧ HasSum (fun n : ℕ => (n:ℝ) * (z^n/Z)) (1/(exp (β*(E-μ))-1)) := by
  have hx := mul_pos hβ (sub_pos.mpr hμ)
  have hz := ((convergence hβ E μ).mpr hμ)
  have e := (hasSum_geometric_of_norm_lt_one (summable_geometric_iff_norm_lt_one.mp hz)).tsum_eq
  refine ⟨e,?_⟩
  simp only [e,div_inv_eq_mul]
  simpa only [activity, Thermal.modeWeight,mul_comm (1-exp (-(β*(E-μ))))] using
    (Thermal.mode_sums hx).2

theorem fermion (β E μ : ℝ) :
    let z := activity β E μ
    let Z := ∑ n : Fin 2, z ^ n.val
    Z = 1 + z ∧ ∑ n : Fin 2, (n.val:ℝ) * (z^n.val/Z) = 1/(exp (β*(E-μ))+1) := by
  simp [Fin.sum_univ_two,activity,exp_neg]
  field_simp

end
end FromAxioms.GrandCanonical
