import math.MassThreshold

/-!
# Reading a pole without assuming a gap

At a positive lower threshold the rescaled two-point function converges
to the mass of the atom times a strictly positive profile. The proof
also works when no pole is present, giving a zero limit.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

theorem at_infinity (x : ℝ) :
    Tendsto (fun n => profile x (step n)) atTop (𝓝 (profile x 0)) := by
  have a : Tendsto step atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp t
  refine tendsto_integral_of_dominated_convergence (F := fun n => density x (step n)) (density x 1)
    (fun n => (integrable x (step_le n)).aestronglyMeasurable) (integrable x le_rfl) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u h
    rw [Real.norm_of_nonneg (density_nonneg _ _ _)]
    have p : 0 ≤ u := (show 0 < u from h).le
    have k := step_le n
    unfold density
    gcongr
  filter_upwards with u
  have c : Continuous (fun s => density x s u) := by unfold density; fun_prop
  exact (c.tendsto 0).comp a

variable {μ : Measure ℝ} {m : ℝ}

theorem bound (h : finite μ) (s : μ (Iio m) = 0) (n : ℕ) :
    scaled μ m n ≤ scaled μ m 0 :=
  integral_mono_ae (h.integral m n) (h.integral m 0)
    ((MassLaplace.supported.mp s).mono fun _ hx => term_le hx n)

theorem supported_iff (h : finite μ) :
    μ (Iio m) = 0 ↔ ∃ C, ∃ᶠ n in atTop, scaled μ m n ≤ C :=
  ⟨fun s => ⟨_,(Eventually.of_forall (bound h s)).frequently⟩,
    fun ⟨_,b⟩ => edge h b⟩

theorem residue (h : finite μ) (s : μ (Iio m) = 0) :
    Tendsto (scaled μ m) atTop (𝓝 (μ.real {m} * profile m 0)) := by
  have e : (∫ x, ({m} : Set ℝ).indicator (fun _ => profile m 0) x ∂μ) =
      μ.real {m} * profile m 0 := by
    rw [integral_indicator (measurableSet_singleton m),integral_singleton,smul_eq_mul]
  rw [← e]
  refine tendsto_integral_of_dominated_convergence (F := term m) (term m 0)
    (fun n => (h.integral m n).aestronglyMeasurable) (h.integral m 0) ?_ ?_
  · intro n
    filter_upwards [MassLaplace.supported.mp s] with x hx
    rw [Real.norm_of_nonneg (term_pos _ _ _).le]
    exact term_le hx n
  filter_upwards [MassLaplace.supported.mp s] with x hx
  rcases hx.eq_or_lt with rfl|hlt
  · simpa [term,MassLaplace.weight] using at_infinity m
  rw [indicator_of_notMem (show x ∉ ({m}:Set ℝ) from hlt.ne')]
  simpa only [zero_mul] using!
    (MassLaplace.decay (sub_neg.mpr hlt)).mul (at_infinity x)

theorem subtract (h : finite μ) (m : ℝ) (n : ℕ) :
    scaled μ m n - μ.real {m} * profile m (step n) = scaled (μ.restrict {m}ᶜ) m n := by
  unfold scaled
  rw [← integral_add_compl (measurableSet_singleton m) (h.integral m n),integral_singleton,
    smul_eq_mul,show term m n m = profile m (step n) by simp [term,MassLaplace.weight],
    add_sub_cancel_left]

theorem shift (μ : Measure ℝ) (m η : ℝ) (n : ℕ) :
    scaled μ (m+η) n = Real.exp (η*(n+1:ℝ)) * scaled μ m n := by
  unfold scaled
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [term,MassLaplace.weight,← mul_assoc,← Real.exp_add]
  congr 2
  ring

end
end Theory.MassProfile
