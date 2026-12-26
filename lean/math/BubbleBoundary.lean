import Mathlib
import math.Irreducible

/-!
# Absorptive part of a massive scalar bubble

Use the subtracted Feynman-parameter logarithm. Additive real
subtractions do not affect the absorptive part. The lower boundary of
the principal logarithm is selected by the Feynman prescription.
-/
namespace Theory.Optical
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open Real Set

def denom (m s x : ℝ) := m^2 - s*x*(1-x)
def below (x ε : ℝ) : ℂ := x - ε * Complex.I
def bubble (m s ε : ℝ) := ∫ x in Icc (0:ℝ) 1, Complex.log (below (denom m s x) ε)

theorem below_limit (x : ℝ) :
    Tendsto (below x) (𝓝[>] 0) (𝓝[{z : ℂ | z.im < 0}] (x:ℂ)) := by
  have hc : Continuous (below x) := by unfold below; fun_prop
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa [below] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp [below,show 0 < ε from hε]

theorem arg_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε => (below x ε).arg) (𝓝[>] 0) (𝓝 (if x < 0 then -π else 0)) := by
  split
  next h =>
    exact (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := x) h rfl).comp (below_limit x)
  next h =>
    have hp := lt_of_le_of_ne (not_lt.mp h) hx.symm
    have hc : ContinuousAt Complex.arg (x:ℂ) :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (.inl hp))
    have hv := hc.tendsto.comp (tendsto_nhdsWithin_iff.mp (below_limit x)).1
    rw [Complex.arg_ofReal_of_nonneg hp.le] at hv
    exact hv

theorem bubble_im (m s : ℝ) {ε : ℝ} (he : 0 < ε) :
    (bubble m s ε).im = ∫ x in Icc (0:ℝ) 1, (below (denom m s x) ε).arg := by
  have hc : Continuous (fun x => Complex.log (below (denom m s x) ε)) := by
    apply Continuous.clog
    · unfold below denom; fun_prop
    · intro x
      exact Complex.mem_slitPlane_iff.mpr (.inr (by simp [below,he.ne']))
  have h := integral_im (𝕜 := ℂ) (hc.continuousOn.integrableOn_Icc (μ := volume)
    (a := 0) (b := 1))
  change (∫ x in Icc (0:ℝ) 1, (Complex.log (below (denom m s x) ε)).im) = (bubble m s ε).im at h
  simpa only [Complex.log_im] using h.symm


theorem absorption (m s : ℝ)
    (h : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), denom m s x ≠ 0) :
    Tendsto (fun ε => (bubble m s ε).im) (𝓝[>] 0)
      (𝓝 (∫ x in Icc (0:ℝ) 1, if denom m s x < 0 then -π else 0)) := by
  let F (ε x : ℝ) := (below (denom m s x) ε).arg
  suffices ht : Tendsto (fun ε => ∫ x in Icc (0:ℝ) 1, F ε x) (𝓝[>] 0)
      (𝓝 (∫ x in Icc (0:ℝ) 1, if denom m s x < 0 then -π else 0)) from
    ht.congr' (eventually_mem_nhdsWithin.mono fun _ he => (bubble_im m s he).symm)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => π)
    (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ?_)
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) ?_
  · have hc : Continuous (fun x => below (denom m s x) ε) := by unfold below denom; fun_prop
    exact hc.measurable.carg.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _
  · exact h.mono fun x hx => arg_limit hx

theorem closed_channel {m s : ℝ} (hm : 0 < m) (hs : s ≤ 0) :
    Tendsto (fun ε => (bubble m s ε).im) (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), 0 < denom m s x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs hx.1) (sub_nonneg.mpr hx.2)) (by positivity))
  have he : (∫ x in Icc (0:ℝ) 1, if denom m s x < 0 then -π else (0:ℝ)) = 0 := by
    trans ∫ _x in Icc (0:ℝ) 1, (0:ℝ)
    · exact integral_congr_ae (hp.mono fun _ hx => ite_eq_right (not_lt.mpr hx.le))
    · simp
  have ht := absorption m s (hp.mono fun _ hx => hx.ne')
  rwa [he] at ht


end
end Theory.Optical
