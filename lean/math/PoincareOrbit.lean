import math.PoincareChart
import math.SmoothParameterIntegral

/-!
# Smooth vectors and compact averages

A smooth orbit has a local smooth extension in the ambient matrix
coordinates. This property defines an invariant complex subspace. A
compact integral with continuous auxiliary parameters is smooth by
pushing the finite integration measure forward to the parameter space.
-/
namespace Theory.PoincareDomain
open SpinPoincare SharpMass Filter Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Action H)

structure Represents (x : H) (f : Ambient → H) : Prop where
  smooth : ContDiff ℝ ∞ f
  agrees : ∀ᶠ g in 𝓝 (1 : Lifted), f (point g) = U g x

def domain : Submodule ℂ H where
  carrier := {x | ∃ f, Represents U x f}
  zero_mem' := ⟨fun _ => 0, contDiff_const, by simp⟩
  add_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨fun z => f z + g z, hf.smooth.add hg.smooth, ?_⟩
    filter_upwards [hf.agrees, hg.agrees] with a ha hb
    rw [ha,hb,map_add]
  smul_mem' := by
    rintro c x ⟨f,hf⟩
    refine ⟨fun z => c • f z, contDiff_const.smul hf.smooth, ?_⟩
    filter_upwards [hf.agrees] with a ha
    rw [ha,map_smul]

theorem smooth_orbit {x : H} (hx : x ∈ domain U) (g : Lifted) :
    ∃ f : Ambient → H, ContDiff ℝ ∞ f ∧ ∀ᶠ k in 𝓝 g, f (point k) = U k x := by
  obtain ⟨f,hf⟩ := hx
  let L := (U g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨fun z => L (f (times (point g⁻¹) z)), L.contDiff.comp
    (hf.smooth.comp (smooth_times contDiff_const contDiff_id)), ?_⟩
  have hu : Tendsto (fun k => g⁻¹*k) (𝓝 g) (𝓝 1) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun k : Lifted => g⁻¹*k)).tendsto g
  filter_upwards [hu.eventually hf.agrees] with k hk
  change U g (f (times _ _)) = _
  rw [← point_mul,hk]
  change (U g * U (g⁻¹*k)) x = _
  rw [← map_mul,mul_inv_cancel_left]

theorem invariant {x : H} (hx : x ∈ domain U) (g : Lifted) : U g x ∈ domain U := by
  obtain ⟨f,hf,he⟩ := smooth_orbit U hx g
  refine ⟨fun z => f (times z (point g)), hf.comp (smooth_times contDiff_id contDiff_const), ?_⟩
  have hu : Tendsto (fun k => k*g) (𝓝 1) (𝓝 g) := by
    simpa using! (continuous_id.mul continuous_const : Continuous (fun k : Lifted => k*g)).tendsto 1
  filter_upwards [hu.eventually he] with k hk
  rw [← point_mul,hk,map_mul]
  rfl

theorem smooth_average {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (K : Set Lifted) (hk : IsCompact K) (a : Lifted → T) (ha : Continuous a)
    (F : Ambient × T → H) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z => ∫ g in K, F (z,a g) ∂Measure.haar) := by
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let μ := (Measure.haar.restrict K).map a
  have : IsFiniteMeasure (Measure.haar.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hμ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hh := hk.image ha
  have hs := MaxwellPotential.smooth_integral (μ := μ) (U := univ) isOpen_univ hh
    (H := F) (fun _ _ _ _ => hf.contDiffAt)
  rw [contDiffOn_univ] at hs
  have hm : a '' K ∈ ae μ := by
    apply (ae_map_iff ha.measurable.aemeasurable hh.measurableSet).mpr
    exact (ae_restrict_mem hk.measurableSet).mono (fun g hg => mem_image_of_mem a hg)
  have he : μ.restrict (a '' K) = μ := Measure.restrict_eq_self_of_ae_mem hm
  have eq (z : Ambient) : (∫ t in a '' K, F (z,t) ∂μ) = (∫ g in K, F (z,a g) ∂Measure.haar) := by
    rw [he]
    have hi : IntegrableOn (fun t => F (z,t)) (a '' K) μ :=
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hh
    rw [IntegrableOn,he] at hi
    exact integral_map ha.measurable.aemeasurable hi.aestronglyMeasurable
  simpa only [eq] using hs

end
end Theory.PoincareDomain
