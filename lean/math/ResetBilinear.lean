import math.ResetOutput
import math.ResetSampling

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

end
end Theory.LocalReset
