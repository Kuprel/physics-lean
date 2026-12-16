import FromAxioms.ResetOutput
import FromAxioms.ResetContraction

/-!
# Vacuum subtraction on the prepared state

Take both arguments of the same post-channel two-point form on
Poisson probes. The real occupation term drops out of the imaginary
part. No assumptions on the correlations of these probes are needed.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def oddProbe (Q : Form) (a s t : ℝ) :=
  (Q (probe a s) (probe a t) - vacuumPair (probe a s) (probe a t)).im

def point (Q : Form) (s t : ℝ) := limUnder (𝓝[>] 0) (fun a => oddProbe Q a (s+t/2) (s-t/2))

def stressOf (Q : Form) (ℏ s : ℝ) := ℏ * deriv (point Q s) 0

def mixture (f : H) : Form := fun u v =>
  (prepared f false u v + prepared f true u v)/2

theorem occupied (f : H) (hn : ⟪f,f⟫_ℂ = 1) (b : Bool) :
    prepared f b f f = if b then 1 else 0 := by
  have h : rest f f = 0 := by rw [rest,hn,one_smul,sub_self]
  simp only [prepared,h,hn,vacuumPair,inner_zero_left,one_mul,zero_add]

theorem vacuum_conj (u v : H) :
    conj (vacuumPair u v) = vacuumPair v u := by
  rw [vacuumPair,vacuumPair,inner_conj_symm,filled_sym]

theorem vacuum_real (f : H) : (vacuumPair f f).im = 0 := by
  have he := congrArg Complex.im (vacuum_conj f f)
  rw [Complex.conj_im] at he
  linarith

theorem compression (f : H) (b : Bool) (u v : H) :
    prepared f b u v - vacuumPair u v =
      (vacuumPair f f + (if b then 1 else 0)) * ⟪u,f⟫_ℂ * ⟪f,v⟫_ℂ -
      ⟪u,f⟫_ℂ * conj (vacuumPair v f) - vacuumPair u f * ⟪f,v⟫_ℂ := by
  rw [vacuum_conj]
  have hs (x y : H) : filled (x-y) = filled x - filled y := map_sub projection x y
  simp only [prepared,vacuumPair,rest,hs,filled_smul,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,inner_conj_symm]
  ring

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

theorem chart_near (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 s, chart R u ∈ Ioo (-1:ℝ) 2 ∧ x R (chart R u) = u := by
  have hm := chart_maps hr hs
  have ho : chart R s ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have ha := (exp_pos _).trans_le (chart_arg hr hs).1
  have hc : Continuous (fun u : ℝ => 1-span R*u) := by fun_prop
  filter_upwards [(chart_rate hr hs).continuousAt (isOpen_Ioo.mem_nhds ho),
    (hc.tendsto s) (lt_mem_nhds ha)] with u hu hp
  refine ⟨hu,?_⟩
  change 0 < 1-span R*u at hp
  rw [x,chart,neg_mul,mul_div_cancel₀ _ hr.ne',neg_neg,exp_log hp,sub_sub_cancel,
    mul_div_cancel_left₀ _ (span_pos hr).ne']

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
end FromAxioms.LocalReset
