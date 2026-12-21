import math.MassPoint

/-!
# A physical energy bound excludes all lighter invariant masses

Polynomial factors in the four-dimensional inversion do not change
the exponential rate. It suffices to have a decay bound at arbitrarily
large positive integers.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Topology Real

variable {F : ℝ → ℝ} {μ : Measure ℝ} {m C : ℝ}

theorem Represents.below (a : Represents F μ)
    (d : ∃ᶠ n : ℕ in atTop, F (n+1:ℝ) ≤ exp (-m*(n+1:ℝ)) * C)
    {w : ℝ} (l : w < m) : μ (Iio w) = 0 := by
  have u : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have t := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ)
    (m-w) (sub_pos.mpr l)).mul_const C).comp u
  simp only [Function.comp_def,rpow_natCast,zero_mul] at t
  apply edge (C := 1) a.finite
  refine (d.and_eventually (t.eventually_le_const zero_lt_one)).mono fun n h => ?_
  rw [a.scaled_eq]
  apply le_trans _ h.2
  have z : 1 ≤ (n+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have s : √(n+1:ℝ) ≤ n+1 := Real.sqrt_le_iff.mpr
    ⟨by positivity,by rw [sq]; exact le_mul_of_one_le_right (by positivity) z⟩
  calc
    _ ≤ exp (w*(n+1:ℝ)) * ((n+1:ℝ) * (n+1:ℝ)) * (exp (-m*(n+1:ℝ)) * C) := by
      have q := h.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (by positivity))
        (by positivity)) q (show 0 ≤ F (n+1:ℝ) by
        rw [a.value]
        apply integral_nonneg_of_ae
        filter_upwards [MassLaplace.supported.mp a.support] with x hx
        exact (kernel_pos hx z).le) (by positivity)
    _ = _ := by
      rw [show -(m-w)*(n+1:ℝ) = w*(n+1:ℝ) + -m*(n+1:ℝ) by ring,exp_add]
      ring

theorem Represents.edge (a : Represents F μ)
    (d : ∃ᶠ n : ℕ in atTop, F (n+1:ℝ) ≤ exp (-m*(n+1:ℝ)) * C) :
    μ (Iio m) = 0 := by
  have l : ∃ᶠ n : ℕ in atTop, F (n+1:ℝ) ≤ exp (-m*(n+1:ℝ)) * |C| :=
    d.mono fun _ h => h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
  apply MassLaplace.supported.mpr
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  by_contra! k
  obtain ⟨w,z,v⟩ := exists_between k
  have b : Ici w ∈ ae μ := MassLaplace.supported.mp (a.below l v)
  exact z.not_ge (Measure.support_subset_of_isClosed isClosed_Ici b hx)

end
end Theory.MassProfile
