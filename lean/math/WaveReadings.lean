import math.SpectralBounds
import math.MetricReadings
import math.WeakFieldPackets

/-!
# The joint momentum spectrum of the measured weak field

Define the spectrum by matrix coefficients of spacetime translations
on helicity and curvature packets. The criterion for a free wave is
the small-source limit of the original metric reading. Even before
closure, a single packet sees the oriented momentum of each such wave.
-/

namespace Theory
noncomputable section
open WeakField MetricReadings VariationalResponse Forces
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

/-- Containment of time marginals is the only input. Their finiteness
and agreement with the characteristic functions follow by pushforward. -/
def ClockSupport (K : Symbol) (allowed : Set ℝ) : Prop :=
  ∀ ν, Law K ν → (ν.map energy).support ⊆ allowed

theorem tracks_iff {allowed : Set ℝ} : Tracks K allowed ↔ ClockSupport K allowed := by
  constructor
  · intro track ν law
    obtain ⟨μ,fin,inside,time⟩ := track ν law
    letI := law.1
    rwa [time_marginal time] at inside
  · intro support ν law
    letI := law.1
    exact ⟨ν.map energy,inferInstance,support ν law,charFun_map_eq_charFunDual_smul energy⟩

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

end WaveReadings

namespace WaveReadings

variable {D : Device} {p : Tests} {G : Type*} {s : G → Set ℝ}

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
end WaveReadings
end
end Theory
