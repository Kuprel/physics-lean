import FromAxioms.ResetAffine
import FromAxioms.ResetCovariance
import FromAxioms.ResetDamping
import FromAxioms.ResetDetector
import FromAxioms.ResetSwap
import FromAxioms.ResetWeak

/-!
# No area-only bound for noisy readout after a local occupation reset

The light sheet sees only the outgoing field, with no extra term for
the sender's auxiliary system. Use the free chiral vacuum covariance,
one normalized mode and the first-order focusing equation. The field
stress is the same for either bit and for the uniform mixture.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

theorem same_mode {R v : ℝ} (hr : 0 < R) (hv : v ∈ Icc (0:ℝ) 1) :
    localMode R (x R v) * √(J R v) = pulse v / √mass := by
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun t => by
    rw [(x_rate R t).deriv]
    exact positive hr t
  have hx : x R v ∈ Icc (0:ℝ) 1 :=
    ⟨(ends hr).1 ▸ hm.monotone hv.1,(ends hr).2 ▸ hm.monotone hv.2⟩
  rw [localMode,indicator_of_mem hx,envelope,chart_x hr,Real.sqrt_mul mass_pos.le]
  have hp := positive hr v
  have hn := mass_pos
  field_simp

variable {G ℏ R s : ℝ}

/-- Differentiate before removing the cutoff. This holds for every
real part of the contraction and every output occupation b. -/
theorem affine_limit (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1)
    (r : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (b : ℝ) :
    Tendsto (fun d => ℏ * deriv (affineOdd R (regular R d) (r d) (c d) b s) 0)
      (𝓝[>] 0) (𝓝 ((solution G ℏ R).T s)) := by
  have he : (solution G ℏ R).T s = ℏ * (flux R (chart R s) / J R (chart R s)^2) := by
    simp only [solution,source]
    ring
  rw [he]
  apply (((reset_limit R r c b (chart_maps hr hs)).div_const
    (J R (chart R s)^2)).const_mul ℏ).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [(rescale (regular_cont R hd) (r d) (c d) b hr hs).deriv]

/-- Remove the cutoff before differentiating. -/
theorem affine_pv (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    ℏ * deriv (split R (principal (pv R) pulse) s) 0 = (solution G ℏ R).T s := by
  rw [(principal_affine hr hs).deriv]
  simp only [solution,source]
  ring

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def loss (G ℏ R : ℝ) :=
  area μ (fun _ => solution G ℏ R) 0 - area μ (fun _ => solution G ℏ R) 1

theorem loss_eq (G ℏ R : ℝ) : loss μ G ℏ R / (4*G*ℏ) = bill G ℏ R := by
  simp [loss,area,bill]

structure Experiment (G ℏ R η : ℝ) : Prop where
  coupling : 0 < G
  range : 0 < R
  local_support : tsupport (localMode R) ⊆ Icc (0:ℝ) 1
  norm_one : ∫ s in (0:ℝ)..1, (localMode R s)^2 = 1
  pullback_mode : ∀ v ∈ Icc (0:ℝ) 1, localMode R (x R v) * √(J R v) = pulse v / √mass
  gate : ∀ b, star (swapGate ladder) * swapGate ladder = 1 ∧
    swapGate ladder * star (swapGate ladder) = 1 ∧ reduced ladder b = reset ladder b
  signal : ∀ b, reset ladder b ((1/4:ℂ) • 1 + (1/2:ℂ) • (star ladder*ladder)) =
    (click b : ℂ) • 1
  trials : (∀ b y, 0 ≤ response b y) ∧ (∀ b, ∑ y, response b y = 1)
  error : errorRate = 1/4
  information : 0 < advantage ∧ advantage ≤ info
  vacuum : ∀ v ∈ Ioo (-1:ℝ) 2, Tendsto (fun a => affineSea R a v) (𝓝[>] 0)
    (𝓝 (principal (pv R) pulse v))
  field : ∀ s ∈ Icc (0:ℝ) 1, ℏ * deriv (split R (principal (pv R) pulse) s) 0 =
    (solution G ℏ R).T s
  regulated_field : ∀ s ∈ Icc (0:ℝ) 1, ∀ (r : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (b : ℝ),
    Tendsto (fun d => ℏ * deriv (affineOdd R (regular R d) (r d) (c d) b s) 0)
      (𝓝[>] 0) (𝓝 ((solution G ℏ R).T s))
  geometry : Sheet G ℏ μ (fun _ => solution G ℏ R)
  start : (solution G ℏ R).A 0 = 1 ∧ (solution G ℏ R).θ 0 = 0
  small : ∀ s ∈ Icc (0:ℝ) 1, size G ℏ R s < η ∧ 0 < (solution G ℏ R).A s
  violation : 0 < loss μ G ℏ R / (4*G*ℏ) ∧ loss μ G ℏ R / (4*G*ℏ) < info

/-- The error is fixed at 1/4. For any positive tolerance, all along
the sheet the weak-field quantities are smaller than the tolerance.
The area in entropy units is also below it and strictly positive. -/
theorem counterexample {η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, Experiment μ G ℏ R η ∧ loss μ G ℏ R / (4*G*ℏ) < η := by
  have h₁ := readout.1
  have h₂ := mass_pos
  have h₃ := lt_min h₁ he
  obtain ⟨R,hr⟩ := exists_gt (2 / (min advantage η * mass))
  have hR : 0 < R := lt_trans (by positivity) hr
  obtain ⟨G,hg,hw⟩ := weak hh hR he
  have hi : loss μ G ℏ R / (4*G*ℏ) < min advantage η := by
    rw [loss_eq]
    apply lt_of_le_of_lt (cost hg hh hR)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hr
    linarith
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hi
  refine ⟨R,G,⟨hg,hR,confined R,normalized hR,fun _ hv => same_mode hR hv,
    dilation concrete,effect concrete,channel,noise,readout,
    fun _ hv => affine_vacuum hR hv,fun _ hs => affine_pv hR hs,
    fun _ hs => affine_limit hR hs,
    ⟨Eventually.of_forall (fun _ => focus hg hh hR),integrable_const _,
      integrable_const _,integrable_const _⟩,initial G ℏ hR,hw,
    ?_,ha.trans_le readout.2⟩,hb⟩
  rw [loss_eq]
  exact cost_pos hg hh hR



end
end FromAxioms.LocalReset
