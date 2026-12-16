import FromAxioms.ResetInfinite
import FromAxioms.ResetExperiment

/-!
# The reset experiment on one algebra for the whole null line

Apply the same auxiliary-mode gate to the same vacuum for every
detector and stress probe. The two outgoing functionals are
normalized and positive on the entire algebra. The point-split
stress of their mixture drives the first-order focusing equation.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap
open Family (continuum full_vacuum)
open NullSlab

def outgoing (f : H) (b : Bool) : continuum.A →ₗ[ℂ] ℂ where
  toFun Z := continuum.ω (reset (lowerOp continuum f) b Z)
  map_add' X Y := by
    cases b <;> simp [reset,erase,mul_add,add_mul,map_add] <;> abel
  map_smul' z X := by
    cases b <;> simp [reset,erase,mul_add]

def measured (f : H) (b : Bool) : Form := fun u v =>
  outgoing f b (continuum.create v * lowerOp continuum u)

def averaged (f : H) : Form := fun u v =>
  (measured f false u v + measured f true u v)/2

theorem whole (f : H) (hn : ⟪f,f⟫_ℂ = 1) : Realization f univ continuum := by
  have hm := full_vacuum.mode (mem_univ f) hn
  refine ⟨?_,hm,dilation hm,fun b => ?_,reduced_positive (M := continuum) hm,
    fun b u _ v _ => full_vacuum.output (mem_univ f) hn (mem_univ _) (mem_univ _) b,
    fun b => ?_⟩
  · simp only [tests,univ_union,insert_eq_of_mem (mem_univ f)]
    exact full_vacuum
  · rw [hm.unital,continuum.unit]
  · rw [effect hm,map_smul,continuum.unit,smul_eq_mul,mul_one,table_eq f hn]
    rfl

theorem measured_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) (b : Bool) :
    measured f b = prepared f b :=
  funext fun u => funext fun v => (whole f hn).correlations b u (mem_univ _) v (mem_univ _)

theorem averaged_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) : averaged f = mixture f := by
  unfold averaged mixture
  rw [measured_eq f hn,measured_eq f hn]

def outside (u : H) := ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) 1 → u s = 0

theorem disjoint_mode {R : ℝ} (hr : 0 < R) {u : H} (hu : outside u) :
    ⟪orbital R,u⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [orbital_ae hr,hu] with s hs he
  by_cases hm : s ∈ Icc (0:ℝ) 1
  · simp [he hm]
  · simp [hs,localMode,hm]

/-- The reset leaves exterior two-field observables unchanged as operators. -/
theorem exterior {R : ℝ} (hr : 0 < R) {u v : H} (hu : outside u) (hv : outside v)
    (b : Bool) :
    reset (lowerOp continuum (orbital R)) b (continuum.create v * lowerOp continuum u) =
      continuum.create v * lowerOp continuum u := by
  have ha := full_vacuum.away (mem_univ _) (mem_univ _) (disjoint_mode hr hv)
  have hb := full_vacuum.away (mem_univ _) (mem_univ _) (disjoint_mode hr hu)
  exact ((whole _ (orbital_unit hr)).mode.mixed b _ _ ha.1 hb.2).1

/-- The cutoff limit exists in a neighborhood of coincidence, even
at each cut. The derivative is taken after this limit. -/
theorem point_regular {R s : ℝ} (hr : 0 < R) {Q : Form} (hq : Pattern R Q)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun a => oddProbe Q a (s+t/2) (s-t/2))
        (𝓝[>] 0) (𝓝 (point Q s t))) ∧ DifferentiableAt ℝ (point Q s) 0 := by
  refine ⟨?_,(sourced hr hq hs 1 1).1.differentiableAt⟩
  have hp : Tendsto (fun t : ℝ => s+t/2) (𝓝 0) (𝓝 s) := by
    simpa using ((show Continuous (fun t : ℝ => s+t/2) by fun_prop).tendsto 0)
  have hm : Tendsto (fun t : ℝ => s-t/2) (𝓝 0) (𝓝 s) := by
    simpa using ((show Continuous (fun t : ℝ => s-t/2) by fun_prop).tendsto 0)
  filter_upwards [hp.eventually (chart_near hr hs),hm.eventually (chart_near hr hs)]
    with t ht hu
  have hl := point_limit hr hq ht.1 hu.1
  rw [ht.2,hu.2] at hl
  rw [point,hl.limUnder_eq]
  exact hl

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

structure GlobalExperiment (G ℏ R η : ℝ) : Prop extends LinkedExperiment μ G ℏ R η where
  single : Realization (orbital R) univ continuum
  local_action : ∀ u v, outside u → outside v → ∀ b,
    reset (lowerOp continuum (orbital R)) b (continuum.create v * lowerOp continuum u) =
      continuum.create v * lowerOp continuum u
  detector_law : ∀ b, detector (orbital R) (measured (orbital R) b) = table (orbital R) b true
  splitting : ∀ s ∈ Icc (0:ℝ) 1,
    let Q := averaged (orbital R)
    (∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun a => oddProbe Q a (s+t/2) (s-t/2))
      (𝓝[>] 0) (𝓝 (point Q s t))) ∧ DifferentiableAt ℝ (point Q s) 0
  source : stressOf (averaged (orbital R)) ℏ = (fieldPencil G ℏ R).T
  individual : ∀ b s, s ∈ Icc (0:ℝ) 1 →
    stressOf (measured (orbital R) b) ℏ s = (fieldPencil G ℏ R).T s
  arbitrarily_small : fieldLoss μ G ℏ R / (4*G*ℏ) < η

/-- One fixed field algebra and vacuum suffice for every tolerance.
Only the choice of the local mode and of the coupling varies. -/
theorem continuum_counterexample {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, GlobalExperiment μ G ℏ R η := by
  obtain ⟨R,G,h,hl⟩ := physical_counterexample μ hh he
  have hr := h.data.range
  have hn := orbital_unit hr
  refine ⟨R,G,h,whole _ hn,fun _ _ hu hv => exterior hr hu hv,?_,?_,?_,?_,hl⟩
  · intro b
    rw [measured_eq _ hn]
    rfl
  · intro s hs
    rw [averaged_eq _ hn]
    exact point_regular hr (mean_pattern hr) hs
  · rw [averaged_eq _ hn]
    rfl
  · intro b s hs
    rw [measured_eq _ hn]
    exact h.per_bit b s hs


end
end FromAxioms.LocalReset
