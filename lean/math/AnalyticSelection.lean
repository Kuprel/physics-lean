import math.ResponseExpansion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A common real parameter for countably many analytic distinctions

When entire functions differ, their restrictions to the real line
differ on an open dense set. One real parameter in any given interval
can distinguish countably many pairs simultaneously.
-/
namespace Theory.AnalyticSelection
noncomputable section
set_option autoImplicit false
open Filter Topology Set
open scoped ENNReal

variable {f g : ℂ → ℂ} {c d : ℕ → ℂ}

theorem all_of_series (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ∞) :
    AnalyticOnNhd ℂ f univ := by
  simpa only [Metric.eball_top_eq_univ] using h.analyticOnNhd

theorem ne_of_coeff (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ∞)
    (k : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ d) 0 ∞)
    {i : ℕ} (a : c i ≠ d i) : f ≠ g := by
  rintro rfl
  have q := h.hasFPowerSeriesAt.eq_formalMultilinearSeries k.hasFPowerSeriesAt
  exact a (congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ q) i)

theorem dense_real (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ) (h : f ≠ g) :
    Dense {t : ℝ | f t ≠ g t} := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨a,ha⟩
  by_contra e
  have k : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] (a:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun m => ht (Complex.ofReal_injective m)
  apply h
  apply hf.eq_of_frequently_eq hg
  apply k.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds ha)] with t ht
  exact of_not_not fun n => e ⟨t,ht,n⟩

theorem common {ι : Type*} [Countable ι] {F G : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (F i) univ) (hg : ∀ i, AnalyticOnNhd ℂ (G i) univ)
    (h : ∀ i, F i ≠ G i) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ i, F i t ≠ G i t := by
  have u : Dense (⋂ i, {t : ℝ | F i t ≠ G i t}) :=
    dense_iInter_of_isOpen (fun i => isOpen_ne_fun
      ((hf i).continuousOn |> continuousOn_univ.mp |>.comp Complex.continuous_ofReal)
      ((hg i).continuousOn |> continuousOn_univ.mp |>.comp Complex.continuous_ofReal))
      (fun i => dense_real (hf i) (hg i) (h i))
  obtain ⟨t,ht,he⟩ := dense_iff_inter_open.mp u _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨t,ht,mem_iInter.mp he⟩

end
end Theory.AnalyticSelection
