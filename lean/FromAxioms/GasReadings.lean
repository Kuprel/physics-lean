import FromAxioms.FlightReadings
import FromAxioms.EinsteinSheet
import FromAxioms.FluxCalibration

/-!
# Gas counts after the initial focusing segment

Start the gas experiment at a cut c strictly before the first caustic.
Use the same geodesic and the same transported frame on both sides
of the cut. The preceding segment need not be filled with this gas.
-/
namespace FromAxioms
noncomputable section
open Set MeasureTheory Filter Topology Real SourceNode FlightReadings
  LightSheets Raychaudhuri MetricLightSheets RayTransport Rays EinsteinSheet
  GasLightSheet GasFlux
open Curvature (SmoothFn smoothD)
open scoped Matrix.Norms.Operator

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
  {p : P → BoltzmannCollision.Four} {F : ℝ → P → ℝ}
  {a : Arc} {e : Extension a} {G ℏ c m : ℝ}

namespace GasReadings

def J (e : Extension a) (c t : ℝ) := (metricOptics e).J (c+t)
def V (e : Extension a) (c t : ℝ) := (metricOptics e).V (c+t)
def R (e : Extension a) (c t : ℝ) := (metricOptics e).R (c+t)

/-- Compare two finite occupation readings, using the surprisal at
the start of the step. -/
def increments (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ)
    (ℏ t : ℝ) (q : P) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), (1 + |log (F t q)|) * |F (t+h) q - F t q| ≤
    h * (2 * π / ℏ * weight p q * F t q)

end GasReadings

structure SourceNode.A19.gasBeam (μ : Measure P) (p : P → BoltzmannCollision.Four)
    (F : ℝ → P → ℝ) (e : Extension a) (G ℏ c m : ℝ) : Prop where
  inside : c ∈ Ioo 0 e.stop
  shell : GasFlux.shell p m
  source : ∃ M : EinsteinSheet.Model (SmoothFn 4) G, M.δ = smoothD 4 ∧ M.g = a.g ∧ M.gi = a.q ∧
    ∀ t ∈ Icc 0 (e.stop-c), RayBundle.components (e.path (c+t)).2.1
      (atPoint M.T (a.x (c+t))) = GasFlux.stress μ p (F t)
  cells : ∀ t ∈ Icc 0 (e.stop-c), Budget μ (weight p) F t
  moments : ∀ t ∈ Ioo 0 (e.stop-c), ∀ i j, Integrable
    (fun q => lower (p q) i * lower (p q) j * F t q) μ
  changes : ∀ t ∈ Ioo 0 (e.stop-c), ∀ᵐ q ∂μ, GasReadings.increments p F ℏ t q
  count : Integrable (fun q => weight p q * F 0 q) μ
  initial : ∃ N b : ℝ, 0 ≤ b ∧ (∀ᵐ q ∂μ, exp (-b) ≤ F 0 q) ∧
    (∫ q, weight p q * F 0 q ∂μ) ≤ N ∧
    (1+b) * N ≤ -expansion (metricOptics e).J (metricOptics e).V c / (4 * (G * ℏ))

namespace GasReadings

omit [MeasurableSpace P] in
theorem slow_reading {q : P} {t : ℝ}
    (d : DifferentiableAt ℝ (fun r => F r q) t) (read : increments p F ℏ t q) :
    (1 + |log (F t q)|) * |deriv (fun r => F r q) t| ≤ 2 * π / ℏ * weight p q * F t q := by
  apply le_of_tendsto (d.hasDerivAt.tendsto_slope_zero_right.abs.const_mul (1 + |log (F t q)|))
  filter_upwards [read,self_mem_nhdsWithin] with h bound hp
  have pos : 0 < h := hp
  rw [smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),mul_left_comm,inv_mul_le_iff₀ pos]
  exact bound

theorem controls (lab : A19.gasBeam μ p F e G ℏ c m) :
    Controls μ p F (J e c) (V e c) G ℏ (e.stop-c) := by
  refine ⟨fun t ht => regular (lab.cells t ht),lab.moments,?_,lab.count,?_⟩
  · intro t ht
    obtain ⟨s,hs,b,hb,env⟩ := (lab.cells t (Ioo_subset_Icc_self ht)).envelope
    filter_upwards [env,lab.changes t ht] with q hq h
    exact slow_reading (hq t (mem_of_mem_nhds hs)).2.1 h
  · obtain ⟨N,b,hb,low,count,bound⟩ := lab.initial
    refine ⟨b,low.mono (fun q hq => ?_),?_⟩
    · refine ⟨(exp_pos _).trans_le hq,?_⟩
      have h := Real.log_le_log (exp_pos _) hq
      rw [log_exp] at h
      linarith
    · have h := (mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 1+b)).trans bound
      simpa only [expansion,deformation,J,V,add_zero] using h

theorem geometry (lab : A19.gasBeam μ p F e G ℏ c m) :
    Geometry (beam μ p F (J e c) (V e c) (R e c)) G (e.stop-c) := by
  have o := metric_propagation e
  have hc := lab.inside
  have shift : MapsTo (fun t => c+t) (Icc 0 (e.stop-c)) (Icc 0 e.stop) :=
    fun t ht => ⟨add_nonneg hc.1.le ht.1,by linarith [ht.2]⟩
  refine ⟨sub_nonneg.mpr hc.2.le,fun t ht => o.riemann _ (shift ht),?_,?_,?_,?_⟩
  · obtain ⟨M,hd,hg,hq,hT⟩ := lab.source
    intro t ht
    obtain ⟨f,hf⟩ := M.ricci_source hd hg hq (a.x (c+t))
    change ∃ z : ℝ, contraction (R e c t) - (8 * π * G) • GasFlux.stress μ p (F t) = z • Horizon.eta
    rw [← hT t ht]
    exact ⟨f,RayBundle.adapted_einstein
      (e.calibrated (Icc_subset_Icc_right e.cut.mem.2 (shift ht))) a.inverse hf⟩
  · intro t ht
    have d := o.deviation _ (shift ht)
    exact ⟨d.velocity.comp_const_add c t,d.law.comp_const_add c t⟩
  · intro t ht
    exact o.regular (c+t) ⟨add_nonneg hc.1.le ht.1,by linarith [ht.2]⟩
  · have sub : Icc (0:ℝ) c ⊆ Icc 0 e.stop := Icc_subset_Icc_right hc.2.le
    have sym := Holography.twist_free_stays_twist_free
      (metricOptics e).J (metricOptics e).V (fun r => tidal ((metricOptics e).R r)) c
      (fun t ht => o.deviation t (sub ht))
      (fun t ht => (o.regular t ⟨ht.1,ht.2.trans_lt hc.2⟩).ne')
      (fun t ht => tidal_symm (o.riemann t (sub ht))) o.twistFree c (right_mem_Icc.mpr hc.1.le)
    simpa only [beam,deformation,J,V,add_zero] using sym

theorem gas_sheet_controls (lab : A19.gasBeam μ p F e G ℏ c m) :
    Geometry (beam μ p F (J e c) (V e c) (R e c)) G (e.stop-c) ∧
    Controls μ p F (J e c) (V e c) G ℏ (e.stop-c) :=
  ⟨geometry lab,controls lab⟩

theorem bound (lab : A19.gasBeam μ p F e G ℏ c m)
    (energy : A22 (fun _ : Unit => levels p)) (hg : 0 < G) (hh : 0 < ℏ) :
    (∫ t in (0:ℝ)..(e.stop-c), flux μ p F t * (J e c t).det) ≤
      ((J e c 0).det - (J e c (e.stop-c)).det) / (4 * (G * ℏ)) :=
  by
    obtain ⟨geom,test⟩ := gas_sheet_controls lab
    exact (FluxCalibration.gas_conditions _ energy () (Set.Subset.refl _) lab.shell geom test).bound hg hh

end GasReadings
end
end FromAxioms
