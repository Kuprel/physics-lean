import math.ResetBilinear
import physics.ResetContraction

/-!
# Vacuum subtraction on the prepared state

Take both arguments of the same post-channel two-point form on
Poisson probes. The real occupation term drops out of the imaginary
part. No assumptions on the correlations of these probes are needed.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

variable {R a s : ℝ}

theorem odd_exact (hr : 0 < R) (ha : 0 < a) (b : Bool) (s t : ℝ) :
    oddProbe (prepared (orbital R) b) a s t =
      sample R a s * legIm R a t - legIm R a s * sample R a t := by
  have he : ⟪orbital R,probe a t⟫_ℂ = (sample R a t : ℂ) := by
    rw [← inner_conj_symm,sample_inner hr ha,Complex.conj_ofReal]
  rw [oddProbe,compression,sample_inner hr ha,he]
  have he' (x : ℝ) : (vacuumPair (probe a x) (orbital R)).im = legIm R a x := rfl
  cases b <;> simp [Complex.mul_im,Complex.mul_re,vacuum_real,he']

theorem odd_mean (hr : 0 < R) (ha : 0 < a) (s t : ℝ) :
    oddProbe (mixture (orbital R)) a s t =
      oddProbe (prepared (orbital R) false) a s t := by
  have h := (odd_exact hr ha true s t).trans (odd_exact hr ha false s t).symm
  simp only [oddProbe,mixture,Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at h ⊢
  linarith

def Pattern (R : ℝ) (Q : Form) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ s t, oddProbe Q a s t =
    sample R a s * legIm R a t - legIm R a s * sample R a t

theorem mean_pattern (hr : 0 < R) : Pattern R (mixture (orbital R)) :=
  fun _ ha s t => (odd_mean hr ha s t).trans (odd_exact hr ha false s t)

theorem point_limit {Q : Form} (hr : 0 < R) (hq : Pattern R Q)
    {v w : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (hw : w ∈ Ioo (-1:ℝ) 2) :
    Tendsto (fun a => oddProbe Q a (x R v) (x R w)) (𝓝[>] 0)
      (𝓝 (((principal (pv R) pulse v * pulse w - pulse v * principal (pv R) pulse w) / mass) /
        √(J R v * J R w))) := by
  have hc := ((sample_limit hr (x R v)).mul (leg_limit hr hw)).sub
    ((leg_limit hr hv).mul (sample_limit hr (x R w)))
  have he : localMode R (x R v) * (-principal (pv R) pulse w / jac R w) -
      (-principal (pv R) pulse v / jac R v) * localMode R (x R w) =
      ((principal (pv R) pulse v * pulse w - pulse v * principal (pv R) pulse w)/mass) /
        √(J R v * J R w) := by
    have hj := positive hr v
    have hk := positive hr w
    have hm := mass_pos
    rw [mode_value hr,mode_value hr,jac,jac,Real.sqrt_mul hj.le]
    field_simp
    simp only [sq_sqrt hm.le]
    ring
  rw [he] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (hq _ ha _ _).symm

theorem sourced {Q : Form} (hr : 0 < R) (hq : Pattern R Q) (hs : s ∈ Icc (0:ℝ) 1)
    (G ℏ : ℝ) :
    HasDerivAt (point Q s) (flux R (chart R s) / J R (chart R s)^2) 0 ∧
    stressOf Q ℏ s = (solution G ℏ R).T s := by
  have he : point Q s =ᶠ[𝓝 0] split R (principal (pv R) pulse) s := by
    have hp : Tendsto (fun t : ℝ => s+t/2) (𝓝 0) (𝓝 s) := by
      simpa using ((show Continuous (fun t : ℝ => s+t/2) by fun_prop).tendsto 0)
    have hm : Tendsto (fun t : ℝ => s-t/2) (𝓝 0) (𝓝 s) := by
      simpa using ((show Continuous (fun t : ℝ => s-t/2) by fun_prop).tendsto 0)
    filter_upwards [hp.eventually (chart_near hr hs),hm.eventually (chart_near hr hs)]
      with t ht hu
    have hl := point_limit hr hq ht.1 hu.1
    rw [ht.2,hu.2] at hl
    exact hl.limUnder_eq
  exact ⟨(principal_affine hr hs).congr_of_eventuallyEq he,by
    rw [stressOf,he.deriv_eq]
    exact affine_pv hr hs⟩

end
end Theory.LocalReset
