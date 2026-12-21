import math.LaplaceWindow

/-!
# The limit of spatial averages

The bounds are proved for finite intervals first. If the integral
of a nonnegative profile has not yet been shown finite, uniformly
bounded averages suffice.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
def length (n : ℕ) := (n:ℝ) + 1

def restricted (n : ℕ) (f : ℝ → ℝ) :=
  (Ioc 0 (length n)).indicator (fun y => (1-y/length n) * f y)

theorem length_pos (n : ℕ) : 0 < length n := by unfold length; positivity

theorem length_large : Tendsto length atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

variable {f : ℝ → ℝ} {R y : ℝ}

theorem window_eq (f : ℝ → ℝ) (n : ℕ) :
    (∫ y in Ioi (0:ℝ), restricted n f y) = window (length n) f := by
  rw [window,intervalIntegral.integral_of_le (length_pos n).le,restricted,
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

theorem window_finite (c : Continuous f) (n : ℕ) : IntegrableOn (restricted n f) (Ioi 0) := by
  have h : Continuous (fun y => (1-y/length n)*f y) := by fun_prop
  apply Integrable.integrableOn
  rw [restricted,integrable_indicator_iff measurableSet_Ioc]
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem weight (p : 0 < R) (v : y ∈ Ioc (0:ℝ) R) :
    0 ≤ 1-y/R ∧ 1-y/R ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one p).mpr v.2),sub_le_self _ (div_nonneg v.1.le p.le)⟩

theorem restricted_le (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    ‖restricted n f y‖ ≤ ‖f y‖ := by
  unfold restricted
  by_cases b : y ∈ Ioc 0 (length n)
  · obtain ⟨u,v⟩ := weight (length_pos n) b
    rw [indicator_of_mem b,norm_mul,Real.norm_of_nonneg u]
    exact mul_le_of_le_one_left (norm_nonneg _) v
  rw [indicator_of_notMem b,norm_zero]
  exact norm_nonneg _

theorem restricted_limit (f : ℝ → ℝ) :
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => restricted n f y) atTop (𝓝 (f y)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y p
  have k := ((tendsto_const_nhds (x := y)).div_atTop length_large).const_sub 1
  rw [sub_zero] at k
  have u := k.mul_const (f y)
  rw [one_mul] at u
  refine u.congr' ?_
  filter_upwards [length_large.eventually (eventually_ge_atTop y)] with n hn
  rw [restricted,indicator_of_mem (show y ∈ Ioc 0 (length n) from ⟨p,hn⟩)]

theorem window_limit (i : IntegrableOn f (Ioi 0)) (c : Continuous f) :
    Tendsto (fun n => window (length n) f) atTop (𝓝 (∫ x in Ioi (0:ℝ), f x)) := by
  refine (tendsto_integral_of_dominated_convergence (F := fun n => restricted n f) _
    (fun n => (window_finite c n).aestronglyMeasurable) i.norm
    (fun n => ae_of_all _ (restricted_le f n)) (restricted_limit f)).congr ?_
  exact fun n => window_eq f n

theorem finite_of_windows (c : Continuous f) (v : ∀ x, 0 ≤ f x)
    {C : ℝ} (e : ∀ R : ℝ, 0 < R → window R f ≤ C) : IntegrableOn f (Ioi 0) := by
  apply integrable_limit (G := fun n => restricted n f) (C := C) (fun n => window_finite c n)
    _ _ (restricted_limit f)
  · intro n
    apply ae_of_all
    intro x
    by_cases b : x ∈ Ioc 0 (length n)
    · rw [restricted,indicator_of_mem b]
      exact mul_nonneg (weight (length_pos n) b).1 (v x)
    rw [restricted,indicator_of_notMem b]
  intro n
  rw [window_eq]
  exact e _ (length_pos n)

theorem Lines.integrate {K : ℝ → ℝ → ℝ} (b : Lines K) (c : ∀ t, 0 < t → Continuous (K t))
    (i : ∀ t, 0 < t → Integrable (K t)) (e : ∀ t, 0 < t → ∀ x : ℝ, K t |x| = K t x) :
    Positive (fun t => ∫ x, K t x) := by
  apply Positive.congr (Positive.scale (c := 2)
    (limit (l := atTop) (f := fun n t => LaplaceTests.window (length n) (K t))
      (F := fun t => ∫ x in Ioi (0:ℝ), K t x)
      (Eventually.of_forall fun n => b.window c (length_pos n))
      (fun t p => window_limit (i t p).integrableOn (c t p))) (by norm_num))
  intro t p
  simpa only [e t p] using (integral_comp_abs (f := K t)).symm

end
end Theory.LaplaceTests
