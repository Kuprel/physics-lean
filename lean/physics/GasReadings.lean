import math.HorizonResponse
import physics.HeatReadings
import physics.Axioms
import physics.FlightReadings
import physics.FluxCalibration
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Set MeasureTheory Filter Topology Real Axioms ExperimentalConditions FlightReadings
  LightSheets Raychaudhuri MetricLightSheets RayTransport Rays EinsteinSheet
  GasLightSheet GasFlux
open Curvature (SmoothFn smoothD)
open scoped Matrix.Norms.Operator

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
  {p : P → BoltzmannCollision.Four} {F : ℝ → P → ℝ}
  {a : Arc} {e : Extension a} {c m : ℝ}
open Scales

structure ExperimentalConditions.GasExperiment (μ : Measure P) (p : P → BoltzmannCollision.Four)
    (F : ℝ → P → ℝ) (e : Extension a) (c m : ℝ) : Prop where
  inside : E160 e c
  shell : E161 p m
  source : ∀ t ∈ Icc 0 (e.stop-c), ∀ k, Horizon.IsLightRay k →
      HeatComparison actionLength (1 / (4 * actionLength * newtonLength)) 1
        (fun s => -Horizon.quad (contraction (GasReadings.R e c t)) k * s)
        (fun _ => Horizon.quad (GasFlux.stress μ p (F t)) k)
  cells : ∀ t ∈ Icc 0 (e.stop-c), CellReadings μ (weight p) F t
  moments : E162 μ p F e c
  changes : E163 μ p F e c
  count : E164 μ p F
  initial : ∃ b, E158 μ F b ∧ E159 μ p F e c b

namespace GasReadings

theorem controls (lab : GasExperiment μ p F e c m) :
    Controls μ p F (J e c) (V e c) newtonLength actionLength (e.stop-c) := by
  have start : 0 ∈ Icc (0:ℝ) (e.stop-c) := ⟨le_rfl,sub_nonneg.mpr lab.inside.2.le⟩
  refine ⟨fun t ht => regular (lab.cells t ht).budget,lab.moments,?_,
    (lab.cells 0 start).budget.count lab.count,?_⟩
  · intro t ht
    obtain ⟨s,hs,b,hb,env⟩ := (lab.cells t (Ioo_subset_Icc_self ht)).budget.envelope
    filter_upwards [env,lab.changes t ht] with q hq h
    exact slow_reading (hq t (mem_of_mem_nhds hs)).2.1 h
  · obtain ⟨b,low,bound⟩ := lab.initial
    refine ⟨(b : ℝ),low.mono (fun q hq => ?_),?_⟩
    · refine ⟨(exp_pos _).trans_le hq,?_⟩
      have h := Real.log_le_log (exp_pos _) hq
      rw [log_exp] at h
      linarith
    · simpa only [E159,expansion,deformation,J,V,add_zero] using bound

theorem geometry (lab : GasExperiment μ p F e c m) :
    Geometry (beam μ p F (J e c) (V e c) (R e c)) newtonLength (e.stop-c) := by
  have o := metric_propagation e
  have hc := lab.inside
  have shift : MapsTo (fun t => c+t) (Icc 0 (e.stop-c)) (Icc 0 e.stop) :=
    fun t ht => ⟨add_nonneg hc.1.le ht.1,by linarith [ht.2]⟩
  refine ⟨sub_nonneg.mpr hc.2.le,fun t ht => o.riemann _ (shift ht),?_,?_,?_,?_⟩
  · intro t ht
    apply HorizonResponse.gas_source μ p (F t) actionLength_pos.ne' newtonLength_pos.ne'
      (o.riemann _ (shift ht))
    exact fun k hk => HeatReadings.jacobson_heat_law
      (lab.source t ht k hk)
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

theorem gas_sheet_controls (lab : GasExperiment μ p F e c m) :
    Geometry (beam μ p F (J e c) (V e c) (R e c)) newtonLength (e.stop-c) ∧
    Controls μ p F (J e c) (V e c) newtonLength actionLength (e.stop-c) :=
  ⟨geometry lab,controls lab⟩

theorem bound (lab : GasExperiment μ p F e c m)
    (energy : A24 (fun _ : Unit => levels p)) :
    (∫ t in (0:ℝ)..(e.stop-c), flux μ p F t * (J e c t).det) ≤
      ((J e c 0).det - (J e c (e.stop-c)).det) / (4 * (newtonLength * actionLength)) :=
  by
    obtain ⟨geom,test⟩ := gas_sheet_controls lab
    exact (FluxCalibration.gas_conditions _ energy () (Set.Subset.refl _) lab.shell geom test).bound newtonLength_pos actionLength_pos
end GasReadings
end
end Theory
