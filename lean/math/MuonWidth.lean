import math.MuonTriangle

/-!
# The tree-level muon decay rate

Use the relativistic decay rule after the spatial delta. The energy
delta is a normalized one-sided window. The two free orientations
give one solid angle and the electron azimuth about the antineutrino.
All three energies are nonnegative and all final masses vanish.
-/
namespace Theory.MuonDecay
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def events (G m ε : ℝ) :=
  ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), ∫ c in Ioo (-1:ℝ) 1, integrand G m ε r s c

def window (G m ε : ℝ) :=
  (∫ _z : ℝ in (-1)..1, ∫ _φ : ℝ in 0..2*π, ∫ _α : ℝ in 0..2*π, events G m ε) /
    (2 * m * ε)

private theorem cut {f : ℝ → ℝ} (b : ℝ) (h : ∀ x, 0 < x → b ≤ x → f x = 0) :
    (∫ x in Ioi (0:ℝ), f x) = ∫ x in Ioo (0:ℝ) b, f x := by
  rw [show Ioo 0 b = Ioi (0:ℝ) ∩ Iio b from rfl,← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  by_cases he : x ∈ Iio b
  · exact (indicator_of_mem he f).symm
  · rw [indicator_of_notMem he,h x hx (le_of_not_gt he)]

theorem finite_box (G m ε : ℝ) :
    events G m ε = ∫ r in Ioo 0 (m+ε), ∫ s in Ioo 0 (m+ε),
      ∫ c in Ioo (-1:ℝ) 1, integrand G m ε r s c := by
  have vanish (r s : ℝ) (h : m+ε ≤ r+s) :
      (∫ c in Ioo (-1:ℝ) 1, integrand G m ε r s c) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro c _
    have e : m+ε ≤ energy r s c := h.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    exact ite_eq_right (fun t : energy r s c ∈ Ioo m (m+ε) => (not_lt.mpr e) t.2)
  unfold events
  rw [cut (m+ε) (f := fun r => ∫ s in Ioi (0:ℝ), ∫ c in Ioo (-1:ℝ) 1,
    integrand G m ε r s c) (by
      intro r _ hr
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      exact vanish r s (hr.trans (le_add_of_nonneg_right (le_of_lt hs))))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact cut _ fun s _ hs => vanish r s (hs.trans (le_add_of_nonneg_left hr.1.le))

theorem radial_integral (G m u : ℝ) :
    (∫ r in (0:ℝ)..u/2, r * density G m r u) = G^2*m*u^5 / (24*(2*π)^5) := by
  have e (r : ℝ) : r * density G m r u =
      4*G^2*m/(2*π)^5 * (u^2*r^2 - 2*u*r^3) := by
    unfold density weight
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow]
  norm_num
  ring

theorem phase_space (G : ℝ) {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    events G m ε = ∫ u in m..(m+ε), G^2*m*u^5 / (24*(2*π)^5) := by
  have row (r : ℝ) (hr : 0 < r) :
      (∫ s in Ioo 0 (m+ε), ∫ c in Ioo (-1:ℝ) 1, integrand G m ε r s c) =
        ∫ u in Ioo m (m+ε), strip G m r u := by
    calc
      _ = ∫ s in Ioo 0 (m+ε), ∫ u in Ioo m (m+ε), slice G m r s u :=
        setIntegral_congr_fun measurableSet_Ioo fun _ hs => transform G hm.le ε hr hs.1
      _ = _ := (inner_swap G m ε r).trans
        (setIntegral_congr_fun measurableSet_Ioo fun _ hu => inner G hr hu)
  rw [finite_box,intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ r in Ioo 0 (m+ε), ∫ u in Ioo m (m+ε), strip G m r u :=
      setIntegral_congr_fun measurableSet_Ioo fun _ hr => row _ hr.1
    _ = _ := (outer_swap G m ε).trans (setIntegral_congr_fun measurableSet_Ioo
      fun _ hu => (outer G hm hu).trans (radial_integral G m _))

theorem rate (G : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (window G m) (𝓝[>] 0) (𝓝 (G^2*m^5/(192*π^3))) := by
  let F (u : ℝ) := G^2*u^5/(192*π^3)
  have hc : Continuous F := by unfold F; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable m m)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply (h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [intervalIntegral.integral_same,sub_zero,smul_eq_mul]
  rw [window,phase_space G hm hε]
  simp only [F,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul]
  field_simp
  ring

end
end Theory.MuonDecay
