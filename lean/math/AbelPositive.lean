import math.AbelFubini
import math.LaplaceClosure
import math.MassReader

/-!
# Positivity of superpositions of mass shells

At each fixed mass the energy density is nonnegative. A second
integration over mass therefore preserves the finite tests.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real MassProfile LaplaceTests

def mixture (μ : Measure ℝ) (t : ℝ) := ∫ m, kernel t m ∂μ

variable {F : ℝ → ℝ} {μ : Measure ℝ} {m : ℝ}

theorem sigma (r : Represents F μ) : SigmaFinite μ := by
  let f (x : ℝ) := exp (-(1:ℝ)*x)
  let s (n : ℕ) := {x : ℝ | 1/((n:ℝ)+1) ≤ f x}
  apply Measure.sigmaFinite_of_countable (Set.countable_range s)
  · rintro _ ⟨n,rfl⟩
    exact (r.finite 1 one_pos).measure_ge_lt_top (by positivity)
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,e⟩ := exists_nat_one_div_lt (show 0 < f x from exp_pos _)
  exact mem_sUnion.mpr ⟨s n,mem_range_self n,e.le⟩

theorem kernel_measurable : Measurable (fun z : ℝ × ℝ => kernel z.1 z.2) := by
  let f (z : (ℝ × ℝ) × ℝ) := shell z.1.1 z.1.2 z.2
  let s := {z : (ℝ × ℝ) × ℝ | z.1.2 < z.2}
  have b : MeasurableSet s := measurableSet_lt (by fun_prop) measurable_snd
  have c : Continuous f := by unfold f shell; fun_prop
  have h := (c.stronglyMeasurable.indicator b).integral_prod_right' (ν := volume)
  convert h.measurable using 1
  funext z
  rw [kernel,← integral_indicator measurableSet_Ioi]
  rfl

theorem kernel_nonneg (t m : ℝ) : 0 ≤ kernel t m :=
  integral_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (exp_pos _).le

theorem kernel_positive (h : 0 ≤ m) : Positive (fun t => kernel t m) := by
  intro ι s t a p b
  have e (i) : a i * kernel (t i) m =
      ∫ E in Ioi m, a i * shell (t i) m E := (integral_const_mul _ _).symm
  simp_rw [e]
  rw [← integral_finsetSum _ (fun i k => (MassUV.at_positive_time h (p _ k)).const_mul _)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E l
  apply (mul_nonneg (sqrt_nonneg (E^2-m^2)) (b E (h.trans (le_of_lt l)))).trans_eq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mixture_positive (u : ∀ᵐ m ∂μ, 0 ≤ m)
    (i : ∀ t, 0 < t → Integrable (kernel t) μ) : Positive (mixture μ) := by
  intro ι s t a p b
  unfold mixture
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j k => (i _ (p _ k)).const_mul _)]
  exact integral_nonneg_of_ae (u.mono fun _ h => kernel_positive h s t a p b)

end
end Theory.RadialTrace
