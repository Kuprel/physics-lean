import QICLean.ManyBody.Sites.Lattice.ChainCut

/-!
# A common choice of weights for every interval

The excitation budget falls as 1/m when a total weight of two is
spread equally among m nested regions. Choose m once using the
interaction cost V per shell, the gap Δ and the allowed radius r.
-/
namespace FromAxioms.SpinInterval
noncomputable section

theorem weights {V Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    ∃ (m : ℕ) (w : ℝ), 0 < w ∧ w ≤ 1/2 ∧ m*w = 2 ∧
      m*(4*w^2*V) ≤ Δ/2 ∧ w/(1-w) ≤ r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 4 (max (32*V/Δ) (4/r)))
  have h4 : (4:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hv := (div_lt_iff₀ hΔ).mp
    ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hm))
  have hs := (div_lt_iff₀ hr).mp
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hm))
  have h : (0:ℝ) < m := by linarith
  have he : (2:ℝ)/m ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨m,2/m,by positivity,he,mul_div_cancel₀ _ h.ne',?_,?_⟩
  · rw [show (m:ℝ)*(4*(2/m)^2*V) = 16*V/m by field_simp; ring]
    exact (div_le_iff₀ h).mpr (by linarith)
  rw [div_le_iff₀ (show (0:ℝ) < 1-2/m by linarith)]
  exact ((div_le_iff₀ h).mpr (show 2 ≤ r/2*m by linarith)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left he hr.le])
end
end FromAxioms.SpinInterval
