import math.WaveReadings
import math.WeakFieldPackets
import physics.Axioms
import physics.ExperimentalConditions
import physics.MetricReadings

namespace Theory
noncomputable section
open Axioms ExperimentalConditions WeakField MetricReadings VariationalResponse Forces
  GravitonMomentum MeasureTheory Set
open scoped InnerProductSpace

namespace WaveReadings

variable {K : Symbol} {D : Device} {p : Tests}

/-- Locate an actual packet. A null momentum is detected by a helicity
state. For a non-null momentum localize a scalar curvature packet. -/
theorem detected (same : A20 p) (test : MetricExperiment D p)
    {k : Vec} {h : Field} (free : Free (response D) k h) :
    ∃ ν, Law (response D) ν ∧ SpinTwoSpectrum.orient k ∈ ν.support := by
  have reg := regular_metric_response same test
  have con := conserves (response D)
  apply (support_iff _).mpr
  rcases PhysicalSpinTwo.orient_mode con ((reg.free_iff k h).mp free)
    with null | ⟨active,allowed,nonzero⟩
  · exact Or.inl (Or.inl (sees 4 null))
  · obtain ⟨f,packet,mem⟩ := CurvaturePackets.localize con active allowed nonzero
    exact Or.inr ⟨f,CurvatureTranslations.measure f,
      (WeakFieldPackets.packet reg f).mpr packet,inferInstance,
      CurvatureTranslations.characteristic f,mem⟩

/-- Both assertions concern the same closed support. No energy bound
or selection of an invariant subset is needed. -/
theorem wave_spectrum (same : A20 p) (test : MetricExperiment D p) :
    CoversWaves (response D) (joint (response D)) ∧
      SpinTwoSpectrum.Covariant (joint (response D)) := by
  constructor
  · intro k h free
    have mem : SpinTwoSpectrum.orient k ∈ joint (response D) :=
      subset_closure (detected same test free)
    have hc := subset_closure mem
    unfold SpinTwoSpectrum.orient at hc
    split at hc
    · exact Or.inl hc
    · exact Or.inr hc
  · rw [joint_eq]
    exact WeakFieldPackets.covariant (regular_metric_response same test)

/-- The measured law cannot have the unrelated zero-only spectrum
from the counterexample, even for a detector with zero response. -/
theorem excludes_singleton (same : A20 p) (test : MetricExperiment D p)
    (zero : response D = 0) : joint (response D) ≠ {0} := by
  intro empty
  have cover := (wave_spectrum same test).1
  rw [empty,zero] at cover
  exact FieldCalibration.uncovered.2.2.2 cover

/-- The energy data and the packet spectrum refer to the same detector. -/
theorem stable {allowed : Set ℝ}
    (same : A20 p) (test : MetricExperiment D p)
    (track : Tracks (response D) allowed) (lower : BddBelow allowed) :
    let K := response D
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Reciprocity.Reciprocal a (-a) c (-c) a ∧
      Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
      joint K = closure gravitons := by
  obtain ⟨E,hE⟩ := lower
  have bound := floor_of_clock track hE
  obtain ⟨cover,cov⟩ := wave_spectrum same test
  have reg := regular_metric_response same test
  have modes := reg.coverage.mp cover
  have con := conserves (response D)
  have hr := SpinTwoSpectrum.reciprocal con modes cov bound
  refine ⟨SpinTwoSpectrum.nonzero con modes cov bound,hr, generates_quadratic hr,?_⟩
  rw [joint_eq] at bound ⊢
  exact WeakFieldPackets.physical_spectrum reg bound
end WaveReadings

namespace WaveReadings

variable {D : Device} {p : Tests} {G : Type*} {s : G → Set ℝ}

/-- One physical generator gives a single lower bound for every packet.
The independent curvature channel then disappears. -/
theorem reciprocity (same : A20 p) (test : MetricExperiment D p)
    (spectrumBound : A24 s) (clock : E139 s (response D)) :
    let K := response D
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Reciprocity.Reciprocal a (-a) c (-c) a ∧
      Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
      joint K = closure gravitons := by
  obtain ⟨g,track⟩ := clock
  exact stable same test (tracks_iff.mpr track) (spectrumBound g)

/-- The quadratic part is exactly Einstein's operator up to a nonzero
factor. The inequality controls the difference for the original reading. -/
theorem linearized_einstein (same : A20 p) (test : MetricExperiment D p)
    (spectrumBound : A24 s) (clock : E139 s (response D)) :
    let K := response D
    let a := shearCoeff K
    a ≠ 0 ∧ (∀ k h, Sym h → leading K k h = (2*a) • einstein k h) ∧
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - (2*a) • einstein k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  obtain ⟨ne,hr,_,_⟩ := reciprocity same test spectrumBound clock
  have eq : ∀ k h, Sym h → leading (response D) k h =
      (2 * shearCoeff (response D)) • einstein k h :=
    fun k h hh => funext fun i => funext fun j =>
      Reciprocity.only_einstein_of_reciprocal (conserves (response D)) hr k h hh i j
  obtain ⟨R,pos,est⟩ := low_energy same test
  refine ⟨ne,eq,R,pos,?_⟩
  intro k hk h hh
  rw [← eq k h hh]
  exact est k hk h hh

/-- The time comparison is attainable. For a stable packet spectrum,
the closed support of the two helicities has a nonnegative time axis. -/
theorem clock_example (K : Symbol) (h : joint K = closure gravitons) :
    ∃ s : Unit → Set ℝ, A24 s ∧ E139 s K := by
  refine ⟨fun _ => Ici 0,fun _ => ⟨0,fun _ hx => hx⟩,(),?_⟩
  intro ν law
  let _ := law.1
  apply Measure.support_subset_of_isClosed isClosed_Ici
  rw [mem_ae_iff,Measure.map_apply energy.measurable measurableSet_Ici.compl]
  rw [Set.preimage_compl,← mem_ae_iff]
  filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
  have incl : q ∈ joint K := subset_closure ⟨ν,law,hq⟩
  rw [h] at incl
  exact PhysicalSpinTwo.floor _ ⟨q,incl,rfl⟩

open Filter Topology

/-- A sharp consistency check. In the full two-coefficient family there is
a clock with an energy floor precisely for the nonzero Einstein line. -/
theorem clock_iff (a c : ℝ) :
    (∃ s : Unit → Set ℝ, A24 s ∧ E139 s (family a c)) ↔ a ≠ 0 ∧ c = a := by
  have con : SpinTwoSpectrum.Conserves a (-a) c (-c) a :=
    (conserved_iff _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
  rw [← Reciprocity.reciprocal_iff a (-a) c (-c) a,← SpinTwoSpectrum.stable_iff con]
  constructor
  · rintro ⟨s,lower,g,track⟩
    obtain ⟨E,he⟩ := lower g
    have b := floor_of_clock (tracks_iff.mpr track) he
    rw [family_joint] at b
    exact (PhysicalSpinTwo.criterion con).mp ⟨E,b⟩
  · intro good
    exact clock_example _ ((family_joint a c).trans (PhysicalSpinTwo.light_only con good))

/-- The earlier nonlinear detector satisfies A20, yet no choice of
a physical clock with the required lower bound can realize it. -/
theorem nonlinear_excluded (spectrumBound : A24 s) :
    ¬ E139 s (response MetricReadings.Example.device) := by
  rw [MetricReadings.Example.recovered]
  rintro ⟨g,h⟩
  exact zero_ne_one ((clock_iff 1 0).mp
    ⟨fun _ => s g,fun _ => spectrumBound g,(),h⟩).2

/-- Scale down the momentum of a symmetric plane wave and divide the
response by the square of the scale. Its limit is the first variation
of the geometric Einstein tensor, up to the same nonzero factor for
every wave. The contracted Bianchi identity gives its conservation. -/
theorem tensor_limit (same : A20 p) (test : MetricExperiment D p)
    (spectrumBound : A24 s) (clock : E139 s (response D)) :
    let K := response D
    let a := shearCoeff K
    a ≠ 0 ∧ ∀ k : Vec, ∀ h : Field, Sym h →
      let L := leading K k h
      Tendsto (fun t : ℝ => (t^2)⁻¹ • K (t • k) h) (𝓝[>] 0) (𝓝 L) ∧
      (∀ i j, L i j • Curvature.cosWave =
        (2*a) • Curvature.einstein (Curvature.waveD k) (Curvature.waveConnection k h)
          (Curvature.waveMetric h) (Curvature.waveInverse h) i j) ∧
      ∀ j, divergence k L j = 0 := by
  obtain ⟨ne,eq,_⟩ := linearized_einstein same test spectrumBound clock
  have reg := regular_metric_response same test
  refine ⟨ne,fun k h hh => ⟨?_,?_,?_⟩⟩
  · have ev : Continuous (fun T : Op => T h) := by fun_prop
    have lim := (ev.tendsto _).comp (reg.limit k)
    simpa only [Function.comp_def, quotient, smul_apply, sub_apply,
      reg.constant hh, sub_zero, reg.leading_term k hh] using lim
  · intro i j
    rw [eq k h hh,Curvature.firstOrder_einstein k h hh]
    exact mul_smul (2 * shearCoeff (response D)) (einstein k h i j) _
  · intro j
    rw [eq k h hh]
    have hz := Curvature.weak_field_conservation_from_bianchi k h hh j
    calc
      _ = (2 * shearCoeff (response D)) * divergence k (einstein k h) j := by
        simp only [divergence,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hz,mul_zero]

open Matrix

set_option maxHeartbeats 600000 in
/-- All the detector and clock comparisons can hold together. In the
two-coefficient family they admit exactly the nonzero Einstein line,
with either sign. The test probabilities below come from an explicit
linear detector. -/
theorem realized_iff (a c : ℝ) :
    (∃ (D : Device) (p : Tests) (s : Unit → Set ℝ),
      A20 p ∧ MetricExperiment D p ∧ response D = family a c ∧ A24 s ∧
      E139 s (response D)) ↔ a ≠ 0 ∧ c = a := by
  constructor
  · rintro ⟨D,p,s,_,_,eq,lower,clock⟩
    rw [eq] at clock
    exact (clock_iff a c).mp ⟨s,lower,clock⟩
  intro good
  obtain ⟨s,lower,clock⟩ := (clock_iff a c).mpr good
  let d : Device := fun k h => family a c k h
  let obs : Tests := fun _ z ij =>
    MetricReadings.Example.meter (push z.1 (change d z.2.1 z.2.2.1 z.2.2.2) ij.1 ij.2)
  have eq : response d = family a c := by
    funext k
    exact (family a c k).hasFDerivAt.fderiv
  have scale (k h t) : change d k h t = t • family a c k h := by
    simp [change,d]
  have small (k h) (q : Field →L[ℝ] ℝ) (hq : q (family a c k h) = 0) :
      QuadraticError (fun t => q (change d k h t)) := by
    refine ⟨0,?_⟩
    filter_upwards with t
    simp [scale,hq]
  refine ⟨d,obs,s,fun _ _ _ _ => rfl,?_,eq,lower,eq.symm ▸ clock⟩
  refine ⟨fun k _ => (family a c k).differentiableAt,?_,?_,?_,?_⟩
  · suffices ContDiff ℝ 5 (Function.uncurry d) from this.contDiffAt
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ 5 (fun z : Vec × Field => candidate a (-a) c (-c) a z.1 z.2 i j)
    unfold candidate ksq contract contract2 tr
    fun_prop
  · apply calibration_of_meter
    refine ⟨MetricReadings.Example.meter,?_,?_⟩
    · intro x y e
      unfold MetricReadings.Example.meter at e
      exact Real.arctan_injective ((div_left_inj' Real.pi_pos.ne').mp (add_right_cancel e))
    · intro L hl k h
      filter_upwards with t i j
      refine ⟨rfl,?_⟩
      have move : change d (L *ᵥ k) (push L h) t = push L (change d k h t) := by
        rw [scale,scale,family_frames a c L hl,map_smul]
      rw [move]
  · intro k h hh i j
    apply small
    exact sub_eq_zero.mpr (Reciprocity.candidate_symm a (-a) c (-c) a k hh i j)
  · intro k h hh j
    exact small k h _ ((conserved_iff a (-a) c (-c) a).mpr ⟨rfl,rfl,rfl⟩ k h hh j)
end WaveReadings

namespace MetricReadings
variable {D : Device} {p : Tests} {G : Type*} {s : G → Set ℝ}

/-- The calibrated metric and packet clock suffice for the leading
Einstein response, including its variational origin. -/
theorem gravity (same : A20 p) (test : MetricExperiment D p)
    (floor : A24 s) (clock : E139 s (response D)) :
    let K := response D
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - (2*a) • einstein k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  obtain ⟨ne,_,estimate⟩ := WaveReadings.linearized_einstein same test floor clock
  exact ⟨ne,(WaveReadings.reciprocity same test floor clock).2.2.1,estimate⟩

end MetricReadings
end
end Theory
