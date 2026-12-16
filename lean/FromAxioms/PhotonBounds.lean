import FromAxioms.PhotonExpansion

/-!
# Error bounds on a low-energy momentum band

In the chosen inertial frame, E bounds the Euclidean length of the
four-momentum. This controls derivatives even near the light cone,
where a virtuality cutoff alone would allow arbitrarily large components.
The norm on amplitudes is the maximum of their four absolute values.
-/
namespace FromAxioms.PhotonBounds
noncomputable section
open Forces MassiveResponse PhotonAction PhotonElimination PhotonExpansion

structure Band (M E : ℝ) (k : Vec) : Prop where
  nonneg : 0 ≤ E
  below_mass : E < M
  size : ∑ i, k i ^ 2 ≤ E^2

variable {M E g : ℝ} {k : Vec}

theorem Band.mass (h : Band M E k) : 0 < M := h.nonneg.trans_lt h.below_mass

theorem Band.gap (h : Band M E k) : E^2 < M^2 :=
  pow_lt_pow_left₀ h.below_mass h.nonneg (by decide)

private theorem sign_size (i : Fin 4) : |sgn i| = 1 := by
  fin_cases i <;> norm_num [sgn, vec4_2, vec4_3]

theorem Band.virtuality (h : Band M E k) : |ksq k| ≤ E^2 := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul, sign_size, one_mul, ← sq, sq_abs]
  exact h.size

theorem Band.pole (h : Band M E k) : |ksq k| < M^2 := h.virtuality.trans_lt h.gap

theorem Band.component (h : Band M E k) (i : Fin 4) : |k i| ≤ E := by
  have hi : k i ^ 2 ≤ E^2 :=
    (Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
      h.size
  nlinarith [sq_abs (k i), h.nonneg]

theorem Band.size_bound (h : Band M E k) : ‖k‖ ≤ E := by
  apply (pi_norm_le_iff_of_nonneg h.nonneg).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact h.component i

theorem Band.pairing_bound (h : Band M E k) (A : Vec) : |kdot k A| ≤ 4 * E * ‖A‖ := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hh (i : Fin 4) (_ : i ∈ Finset.univ) : |sgn i * k i * A i| ≤ E * ‖A‖ := by
    rw [abs_mul, abs_mul, sign_size, one_mul, ← Real.norm_eq_abs (A i)]
    exact mul_le_mul (h.component i) (norm_le_pi_norm A i) (norm_nonneg _) h.nonneg
  simpa [mul_assoc] using (Finset.sum_le_card_nsmul _ _ _ hh)

theorem Band.maxwell_bound (h : Band M E k) (A : Vec) :
    ‖leading k A‖ ≤ 5 * E^2 * ‖A‖ := by
  rw [form]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  calc
    _ ≤ E^2 * ‖A‖ + (4 * E * ‖A‖) * E :=
      add_le_add (mul_le_mul_of_nonneg_right h.virtuality (norm_nonneg _))
        (mul_le_mul (h.pairing_bound A) h.size_bound (norm_nonneg _)
          (le_trans (abs_nonneg _) (h.pairing_bound A)))
    _ = _ := by ring


theorem Band.ratio_bound (h : Band M E k) : |ratio M k| ≤ E^2 / M^2 := by
  rw [ratio, abs_div, abs_neg, abs_of_nonneg (sq_nonneg M)]
  exact div_le_div_of_nonneg_right h.virtuality (sq_nonneg M)

theorem Band.small (h : Band M E k) : E^2 / M^2 < 1 :=
  (div_lt_one (sq_pos_of_pos h.mass)).mpr h.gap

/-- Uniform estimate after retaining n corrections beyond the Maxwell term. -/
theorem Band.remainder (h : Band M E k) (g : ℝ) (A : Vec) (n : ℕ) :
    ‖effective M g k A - truncation M g k A n‖ ≤
      g^2 * (E^2 / M^2)^(n+1) / (1 - E^2 / M^2) * ‖leading k A‖ := by
  rw [tail h.pole, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (sq_nonneg g), abs_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr h.small) ?_
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) h.ratio_bound _) (sq_nonneg _)
  · exact le_trans (sub_le_sub_left ((le_abs_self _).trans h.ratio_bound) _) (le_abs_self _)

/-- No division by the value of the leading symbol is needed. -/
theorem Band.relative (h : Band M E k) (g : ℝ) (A : Vec) :
    ‖effective M g k A - leading k A‖ ≤ g^2 * E^2 / (M^2 - E^2) * ‖leading k A‖ := by
  have hm := (sq_pos_of_pos h.mass).ne'
  have hd : 1 - E^2 / M^2 = (M^2 - E^2) / M^2 := by rw [sub_div, div_self hm]
  have ht := h.remainder g A 0
  rw [lowest, zero_add, pow_one, hd, ← mul_div_assoc, div_div_div_cancel_right₀ hm] at ht
  exact ht

theorem Band.absolute (h : Band M E k) (g : ℝ) (A : Vec) :
    ‖effective M g k A - leading k A‖ ≤ 5 * g^2 * E^4 / (M^2 - E^2) * ‖A‖ := by
  have hd := sub_pos.mpr h.gap
  apply (h.relative g A).trans
  calc
    _ ≤ g^2 * E^2 / (M^2 - E^2) * (5 * E^2 * ‖A‖) :=
      mul_le_mul_of_nonneg_left (h.maxwell_bound A) (by positivity)
    _ = _ := by ring

theorem Band.half_mass (h : Band M E k) (hs : E ≤ M/2) (g : ℝ) (A : Vec) :
    ‖effective M g k A - leading k A‖ ≤ g^2 / 3 * ‖leading k A‖ := by
  apply (h.relative g A).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_div_assoc, div_eq_mul_one_div (g^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_div_iff₀ (sub_pos.mpr h.gap) (by norm_num : (0 : ℝ) < 3)]
  nlinarith [h.nonneg, h.mass]

/-- Timelike momenta at the edge of the band saturate the relative bound. -/
theorem sharp (hE : 0 ≤ E) (hM : E < M) (g : ℝ) (A : Vec) :
    let p : Vec := ![E, 0, 0, 0]
    Band M E p ∧ ‖effective M g p A - leading p A‖ =
      g^2 * E^2 / (M^2 - E^2) * ‖leading p A‖ := by
  intro p
  have h : Band M E p := by
    refine ⟨hE, hM, ?_⟩
    simp [p, Fin.sum_univ_four, vec4_2, vec4_3]
  have ht : ksq p = -E^2 := by simp [p, ksq_eq, vec4_2, vec4_3, sq]
  have hd := sub_pos.mpr h.gap
  refine ⟨h, ?_⟩
  rw [effective, ht, mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg, add_smul, one_smul,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Starting from arbitrary gauge-invariant coefficients in the action,
extremizing over the heavy field gives the asserted Maxwell approximation. -/
theorem from_action {b d u : ℝ} (hs : Gauge M g b d u) (h : Band M E k) (J A : Vec) :
    (∃ B : Vec, ∀ X Y : Vec, HasDerivAt (fun t : ℝ =>
      action M g b d u k (A + t • X) (B + t • Y) - kdot J (A + t • X)) 0 0) →
    kdot k J = 0 ∧ ‖J - leading k A‖ ≤ 5 * g^2 * E^4 / (M^2 - E^2) * ‖A‖ := by
  obtain ⟨rfl, rfl, rfl⟩ := (coefficients ..).mp hs
  intro hsol
  rw [← (full_solution h.mass h.pole g J A).mp hsol]
  exact ⟨conserved .., h.absolute g A⟩

end
end FromAxioms.PhotonBounds
