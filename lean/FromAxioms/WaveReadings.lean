import FromAxioms.Curvature
import FromAxioms.MetricReadings
import FromAxioms.WeakFieldPackets

/-!
# The joint momentum spectrum of the measured weak field

Define the spectrum by matrix coefficients of spacetime translations
on helicity and curvature packets. The criterion for a free wave is
the small-source limit of the original metric reading. Even before
closure, a single packet sees the oriented momentum of each such wave.
-/

namespace FromAxioms
noncomputable section
open SourceNode WeakField MetricReadings VariationalResponse Forces
  GravitonMomentum MeasureTheory Set
open scoped InnerProductSpace

namespace WaveReadings

/-- The two helicities use their unitary actions. The scalar channel
uses the curvature of a packet solving the measured equation at long
wavelengths. No spectral condition on any plane wave occurs here. -/
def Law (K : Symbol) (ν : Measure Vec) : Prop :=
  IsFiniteMeasure ν ∧
    ((∃ n : ℤ, (n = 4 ∨ n = -4) ∧ ∃ f : ParticleHilbert.LightSpace,
      ∀ L, charFunDual ν L = ⟪f,ParticleHilbert.light n
        (MomentumSpectrum.translate (MomentumSpectrum.displacement L)) f⟫_ℂ) ∨
    (∃ f : CurvatureTranslations.Space, WeakFieldPackets.Packet K f ∧
      ∀ L, charFunDual ν L = ⟪f,CurvatureTranslations.translation L f⟫_ℂ))

def joint (K : Symbol) : Set Vec :=
  closure {q | ∃ ν, Law K ν ∧ q ∈ ν.support}

variable {K : Symbol} {D : Device} {p : Tests}

theorem support_iff (q : Vec) :
    (∃ ν, Law K ν ∧ q ∈ ν.support) ↔
      q ∈ gravitons ∪ {r | WeakFieldPackets.Reads K r} := by
  constructor
  · rintro ⟨ν,⟨fin,h⟩,mem⟩
    rcases h with ⟨n,hn,f,read⟩ | ⟨f,packet,read⟩
    · rcases hn with rfl | rfl
      · exact Or.inl (Or.inl ⟨f,ν,fin,read,mem⟩)
      · exact Or.inl (Or.inr ⟨f,ν,fin,read,mem⟩)
    · exact Or.inr ⟨f,ν,packet,fin,read,mem⟩
  · rintro ((⟨f,ν,fin,read,mem⟩ | ⟨f,ν,fin,read,mem⟩) | ⟨f,ν,packet,fin,read,mem⟩)
    · exact ⟨ν,⟨fin,Or.inl ⟨4,Or.inl rfl,f,read⟩⟩,mem⟩
    · exact ⟨ν,⟨fin,Or.inl ⟨-4,Or.inr rfl,f,read⟩⟩,mem⟩
    · exact ⟨ν,⟨fin,Or.inr ⟨f,packet,read⟩⟩,mem⟩

theorem joint_eq (K : Symbol) : joint K = WeakFieldPackets.spectrum K :=
  congrArg closure (Set.ext fun q => support_iff q)

/-- Locate an actual packet. A null momentum is detected by a helicity
state. For a non-null momentum localize a scalar curvature packet. -/
theorem detected (same : A19 p) (test : A19.metric D p)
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
theorem wave_spectrum (same : A19 p) (test : A19.metric D p) :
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
theorem excludes_singleton (same : A19 p) (test : A19.metric D p)
    (zero : response D = 0) : joint (response D) ≠ {0} := by
  intro empty
  have cover := (wave_spectrum same test).1
  rw [empty,zero] at cover
  exact FieldCalibration.uncovered.2.2.2 cover

/-- Evaluate the packet's translation phase on the time axis. -/
def energy : StrongDual ℝ Vec := ContinuousLinearMap.proj (0 : Fin 4)

/-- Time measurements alone determine this marginal. -/
theorem time_marginal {ν : Measure Vec} {μ : Measure ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (time : ∀ t : ℝ, charFun μ t = charFunDual ν (t • energy)) :
    μ = ν.map energy := by
  apply Measure.ext_of_charFun
  funext t
  rw [time,charFun_map_eq_charFunDual_smul]

/-- It suffices to compare the time autocorrelation of each packet with
a clock. The clock need not resolve spatial momenta. -/
def Tracks (K : Symbol) (allowed : Set ℝ) : Prop :=
  ∀ ν, Law K ν → ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.support ⊆ allowed ∧
    ∀ t : ℝ, charFun μ t = charFunDual ν (t • energy)

theorem energy_support {allowed : Set ℝ} (track : Tracks K allowed) :
    SpinTwoSpectrum.energies (joint K) ⊆ closure allowed := by
  rintro _ ⟨q,hq,rfl⟩
  suffices MapsTo energy {x | ∃ ν, Law K ν ∧ x ∈ ν.support} allowed from
    this.closure energy.continuous hq
  rintro x ⟨ν,law,hx⟩
  obtain ⟨μ,fin,inside,time⟩ := track ν law
  let _ := law.1
  rw [time_marginal time] at inside
  exact inside (support_map hx energy.continuous energy.measurable)

/-- Any lower bound on the one clock transfers to the whole joint support. -/
theorem floor_of_clock {allowed : Set ℝ} {E : ℝ}
    (track : Tracks K allowed) (bound : E ∈ lowerBounds allowed) :
    PremiseLinks.EnergyFloor (SpinTwoSpectrum.energies (joint K)) E :=
  fun _ hx => closure_minimal (show allowed ⊆ Ici E from fun _ he => bound he)
    isClosed_Ici (energy_support track hx)

/-- The energy data and the packet spectrum refer to the same detector. -/
theorem stable {allowed : Set ℝ}
    (same : A19 p) (test : A19.metric D p)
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

/-- A22 in the packet experiment. The same generator resolves all packets.
Only time translations of each packet are calibrated. -/
def SourceNode.A22.packetClock {G : Type*} (s : G → Set ℝ) (K : Symbol) : Prop :=
  ∃ g, WaveReadings.Tracks K (s g)

namespace WaveReadings

variable {D : Device} {p : Tests} {G : Type*} {s : G → Set ℝ}

/-- One physical generator gives a single lower bound for every packet.
The independent curvature channel then disappears. -/
theorem reciprocity (same : A19 p) (test : A19.metric D p)
    (a22 : A22 s) (clock : A22.packetClock s (response D)) :
    let K := response D
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Reciprocity.Reciprocal a (-a) c (-c) a ∧
      Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
      joint K = closure gravitons := by
  obtain ⟨g,track⟩ := clock
  exact stable same test track (a22 g)

/-- The quadratic part is exactly Einstein's operator up to a nonzero
factor. The inequality controls the difference for the original reading. -/
theorem linearized_einstein (same : A19 p) (test : A19.metric D p)
    (a22 : A22 s) (clock : A22.packetClock s (response D)) :
    let K := response D
    let a := shearCoeff K
    a ≠ 0 ∧ (∀ k h, Sym h → leading K k h = (2*a) • einstein k h) ∧
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - (2*a) • einstein k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  obtain ⟨ne,hr,_,_⟩ := reciprocity same test a22 clock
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
    ∃ s : Unit → Set ℝ, A22 s ∧ A22.packetClock s K := by
  refine ⟨fun _ => Ici 0,fun _ => ⟨0,fun _ hx => hx⟩,(),?_⟩
  intro ν law
  let _ := law.1
  refine ⟨ν.map energy,inferInstance,?_,charFun_map_eq_charFunDual_smul energy⟩
  apply Measure.support_subset_of_isClosed isClosed_Ici
  rw [mem_ae_iff,Measure.map_apply energy.measurable measurableSet_Ici.compl]
  rw [Set.preimage_compl,← mem_ae_iff]
  filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
  have incl : q ∈ joint K := subset_closure ⟨ν,law,hq⟩
  rw [h] at incl
  exact PhysicalSpinTwo.floor _ ⟨q,incl,rfl⟩

open Filter Topology

theorem unforced_family (a c : ℝ) (k : Vec) (h : Field) :
    WeakFieldPackets.Unforced (family a c) k h ↔ candidate a (-a) c (-c) a k h = 0 := by
  have hc : Tendsto (fun t : ℝ => (t^2)⁻¹ • family a c (t • k) h) (𝓝[>] 0)
      (𝓝 (candidate a (-a) c (-c) a k h)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    have eq : family a c (t • k) h = t^2 • candidate a (-a) c (-c) a k h :=
      funext fun i => funext fun j =>
        PremiseLinks.candidate_two_derivatives _ _ _ _ _ t k h i j
    rw [eq,inv_smul_smul₀ (pow_ne_zero 2 hp.ne')]
  exact ⟨fun lim => tendsto_nhds_unique hc lim,fun e => by rw [e] at hc; exact hc⟩

theorem family_joint (a c : ℝ) :
    joint (family a c) = PhysicalSpinTwo.joint a (-a) c (-c) a := by
  simp only [joint_eq,WeakFieldPackets.spectrum,PhysicalSpinTwo.joint,WeakFieldPackets.Reads,
    PhysicalSpinTwo.Reads,WeakFieldPackets.Packet,CurvaturePackets.Packet,unforced_family]

/-- A sharp consistency check. In the full two-coefficient family there is
a clock with an energy floor precisely for the nonzero Einstein line. -/
theorem clock_iff (a c : ℝ) :
    (∃ s : Unit → Set ℝ, A22 s ∧ A22.packetClock s (family a c)) ↔ a ≠ 0 ∧ c = a := by
  have con : SpinTwoSpectrum.Conserves a (-a) c (-c) a :=
    (conserved_iff _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
  rw [← Reciprocity.reciprocal_iff a (-a) c (-c) a,← SpinTwoSpectrum.stable_iff con]
  constructor
  · rintro ⟨s,lower,g,track⟩
    obtain ⟨E,he⟩ := lower g
    have b := floor_of_clock track he
    rw [family_joint] at b
    exact (PhysicalSpinTwo.criterion con).mp ⟨E,b⟩
  · intro good
    exact clock_example _ ((family_joint a c).trans (PhysicalSpinTwo.light_only con good))

/-- The earlier nonlinear detector satisfies A19, yet no choice of
a physical clock with the required lower bound can realize it. -/
theorem nonlinear_excluded (a22 : A22 s) :
    ¬ A22.packetClock s (response MetricReadings.Example.device) := by
  rw [MetricReadings.Example.recovered]
  rintro ⟨g,h⟩
  exact zero_ne_one ((clock_iff 1 0).mp
    ⟨fun _ => s g,fun _ => a22 g,(),h⟩).2


/-- Scale down the momentum of a symmetric plane wave and divide the
response by the square of the scale. Its limit is the first variation
of the geometric Einstein tensor, up to the same nonzero factor for
every wave. The contracted Bianchi identity gives its conservation. -/
theorem tensor_limit (same : A19 p) (test : A19.metric D p)
    (a22 : A22 s) (clock : A22.packetClock s (response D)) :
    let K := response D
    let a := shearCoeff K
    a ≠ 0 ∧ ∀ k : Vec, ∀ h : Field, Sym h →
      let L := leading K k h
      Tendsto (fun t : ℝ => (t^2)⁻¹ • K (t • k) h) (𝓝[>] 0) (𝓝 L) ∧
      (∀ i j, L i j • Curvature.cosWave =
        (2*a) • Curvature.einstein (Curvature.waveD k) (Curvature.waveConnection k h)
          (Curvature.waveMetric h) (Curvature.waveInverse h) i j) ∧
      ∀ j, divergence k L j = 0 := by
  obtain ⟨ne,eq,_⟩ := linearized_einstein same test a22 clock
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
      A19 p ∧ A19.metric D p ∧ response D = family a c ∧ A22 s ∧
      A22.packetClock s (response D)) ↔ a ≠ 0 ∧ c = a := by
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
  refine ⟨fun k => (family a c k).differentiableAt,?_,
    fun _ _ _ => MetricReadings.Example.binary _,?_,?_,?_⟩
  · suffices ContDiff ℝ 5 (Function.uncurry d) from this.contDiffAt
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ 5 (fun z : Vec × Field => candidate a (-a) c (-c) a z.1 z.2 i j)
    unfold candidate ksq contract contract2 tr
    fun_prop
  · refine ⟨MetricReadings.Example.meter,?_,?_⟩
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
end
end FromAxioms
