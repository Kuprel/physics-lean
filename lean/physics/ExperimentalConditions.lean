import math.ActionReadings
import math.BathReadings
import math.BoundaryCutoffs
import math.CaptureReadings
import math.ChannelReadings
import math.CollisionCell
import math.ComponentReadings
import math.FamilyReadings
import math.FieldLocality
import math.FlightReadings
import math.HistoryReadings
import math.HorizonResponse
import math.InteriorReadings
import math.LehmannReadings
import math.LightReadings
import math.LocalizedEntropy
import math.MassBins
import math.MassReadings
import math.MaxwellReadings
import math.PhotonInterference
import physics.Axioms
import math.MetricReadings
import math.PacketSpectrum
import math.PairReadings
import math.RecordSignals
import math.ReplicaResponse
import math.ResponseEstimates
import math.ScalarPatches
import math.ScatteringReadings
import math.SealedReadings
import math.ShellReadings
import math.SlabSignals
import math.SliceReadings
import math.SpectralBudgets
import math.StaticExperiments
import math.StationaryVacuum
import math.StorageReadings
import math.SurfaceReadings
import math.TaggedReadings
import math.ThermalClock
import math.VectorReadings
import math.WaveReadings
import math.WeakOrientation
import math.WedgeReadings
import math.WorkReadings
import physics.QuadratureReadings
import physics.Scales

/-!
# Experimental conditions

Each E number denotes a predicate on a particular setup, sample or
measurement. Theorems take it as an argument or prove it for a model.
Structures group conditions that must hold for the same data. They add
no postulates. General laws are in `Axioms.lean` and independent numerical
inputs in `Constants.lean`. See `../results.tsv` for the index.
-/

namespace Theory.ExperimentalConditions
noncomputable section

/-! ## Static measurements of a chosen neutral pair -/

section
open StaticExperiments Filter Topology
variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

/-- E1. Nonnegative inward acceleration for the fixed neutral pair. -/
def E1 : Prop := ∀ r > clearance T, 0 ≤ T.bare T.pair r

/-- E2. Decay at infinite separation. -/
def E2 : Prop := Tendsto (T.bare T.pair) atTop (𝓝 0)

/-- E3. A nonzero inverse-power lower bound in magnitude for all large
separations. No specific exponent or asymptotic coefficient is assumed. -/
def E3 : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧
    ∀ r > R, c ≤ r ^ n * |T.bare T.pair r|

/-- E4. One lower fraction for every admissible shield and separation.
The product form also makes sense when the bare signal is zero. -/
def E4 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ b, ∀ r > clearance T, T.admissible T.pair b r →
    η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * T.screened T.pair b r
end

/-! ## Recorded signals and clocks -/

section
open Set SignalAccess Causality
open scoped NNReal

open RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- E5. Joint event records distinguish events. -/
def E5 (D : Experiment F X E) : Prop :=
  ∀ x y, (∀ i, D.chart i x = D.chart i y) → x = y

/-- E6. A shared chart position permits a local handoff. -/
def E6 (D : Experiment F X E) : Prop :=
  ∀ i x y, D.chart i x = D.chart i y → D.can i x y

/-- E7. Two successive transfers can be relayed. -/
def E7 (D : Experiment F X E) : Prop :=
  ∀ i x y z, D.can i x y → D.can i y z → D.can i x z

/-- A shared record experiment. Distinct events can be told apart
somewhere. A local handoff and a relay of possible transfers are possible.
Frame independence of the probabilities is the general A22 predicate. -/
structure EventLocality (D : Experiment F X E) : Prop where
  separate : E5 D
  handoff : E6 D
  relay : E7 D

/-- E8. An attainable speed is positive. -/
def E8 (D : Experiment F X E) : Prop :=
  ∃ s, 0 < s ∧ s ∈ D.speeds

/-- E9. The set of attainable speeds is closed. -/
def E9 (D : Experiment F X E) : Prop :=
  IsClosed D.speeds

/-- E10. An observed trip can be replayed at its speed in any direction. -/
def E10 (D : Experiment F X E) : Prop :=
  ∀ i l, 0 < D.elapsed i l → ∀ (v : E),
  ‖v‖ * D.elapsed i l = (D.distance i l : ℝ) →
  ∀ (j : F) (p : E × ℝ) (t : ℝ), 0 < t →
    ∃ x y, D.chart j x = p ∧ D.chart j y - D.chart j x = (t • v,t) ∧ D.can j x y

/-- Reproducible trips. One positive-duration transfer moves a nonzero distance.
Attainable speeds are closed. A positive-duration trip can be replayed
at its measured speed in any direction, from any starting coordinates,
for any positive time. No candidate for a maximum is supplied. -/
structure TripReplay (D : Experiment F X E) : Prop where
  forward : E8 D
  closed : E9 D
  replay : E10 D
end

section
open RecordSignals FrameReadings Causality ParticleFrames FreeAction
  SignalAccess RodCalibration Set Filter Topology Matrix
open scoped InnerProductSpace

variable {F X : Type*}

/-- E11. The measured rest mass is positive. -/
def E11 (m : ℝ) : Prop :=
  0 < m

/-- E12. A timelike displacement has a rest frame. -/
def E12 (D : Experiment F X Space) : Prop :=
  ∀ i x y, BeforeC D.limit (D.chart i x) (D.chart i y) →
  ∃ j, (D.chart j y - D.chart j x).1 = 0

/-- E13. The rest action adds over consecutive durations. -/
def E13 (S : Event → ℝ) : Prop :=
  ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → S (0,t+u) = S (0,t) + S (0,u)

/-- E14. The unit rest action fixes the mass scale. -/
def E14 (D : Experiment F X Space) (m : ℝ) (S : Event → ℝ) : Prop :=
  S (0,1) = -(m * D.limit^2)

/-- On a straight timelike segment, a rest frame exists. At rest, the
reading adds over consecutive durations. A single unit fixes the mass
scale. The scalar clock axiom supplies measurability. -/
structure RestAction (D : Experiment F X Space) (m : ℝ)
    (S : Event → ℝ) : Prop where
  mass : E11 m
  rest : E12 D
  add : E13 S
  unit : E14 D m S
end

/-! ## Long range channels and collisions -/

section
open StaticExperiments

open PhysicalConsequences PhysicalInputs Forces QEDScattering
  Filter Set Topology Matrix

variable {P S ι : Type*} {T : StaticTest P S} {g : ι → ℝ} {meet : ι → ι → Prop}

-- E15 Isolation of an interaction by screening
/-- Isolation of the proposed channel. Admissible screens can
approximate its calibrated response using finitely many species at each
large separation. Neither a perfect screen nor a finite species universe
is required. -/
def E15 (T : StaticTest P S) (g : ι → ℝ) : Prop :=
  ∀ᶠ r in atTop, ∃ (s : Finset ι) (k : ι → ℝ),
    (∑ i ∈ s, g i * k i) ∈ closure ((fun b => T.screened T.pair b r) ''
      {b | T.admissible T.pair b r})

open ChannelReadings

/-- E16. Two descriptions of a deflection give a single differential
response. Only the contrast needs a limit. -/
def E16 (g : ι → ℝ) (meet : ι → ι → Prop)
    (p : Bool → ι × ι → ℝ → ℝ) : Prop :=
  ∀ i j, meet i j → Contrast (g i) (g j) (p false (i,j)) (p true (i,j))
end

section
open PhysicalConsequences ChannelReadings Filter Set Topology
variable {ι : Type*} {meet : ι → ι → Prop}

open CollisionCell

/-- E17. Nonzero transfers use available collision links. -/
def E17 (meet : ι → ι → Prop) (cell : ι → Set (Reading ι)) : Prop :=
  ∀ a, ∀ x ∈ cell a, x.run.allowed meet

/-- E18. The final cell reading matches the net transfer. -/
def E18 (cell : ι → Set (Reading ι)) : Prop :=
  ∀ a, ∀ x ∈ cell a, x.final = x.run.out a

/-- E19. Attainable profiles approach a common equilibrium. -/
def E19 (cell : ι → Set (Reading ι)) : Prop :=
  ∃ v : ι → ℝ, ∀ a, ∀ ε : ℝ, 0 < ε → ∃ x ∈ cell a,
  ∀ s : Finset ι, ∑ i ∈ s, |x.final i - v i| < ε

/-- A closed collision cell. The family of attainable records
depends on the species receiving the unit impulse. Only recorded
nonzero transfers need a deflection test. The profile is common to all
inputs but neither a common time nor a finite species list is required. -/
structure ClosedCell (meet : ι → ι → Prop)
    (cell : ι → Set (Reading ι)) : Prop where
  exchange : E17 meet cell
  balance : E18 cell
  relaxation : E19 cell
end

/-! ## Work and response measurements -/

section
open Set FiniteGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
  {I : Type*} {s : I → Set ℝ} {g : I} {vac : ℝ}

/-- E20. Work is a potential difference. -/
def E20 (B : E →ₗ[ℝ] E) (W : E → ℝ) : Prop :=
  WorkReadings.conservative B W

/-- E21. The zero-frequency force agrees with the static response. -/
def E21 (B : E →ₗ[ℝ] E) (F : ℝ → E → E) : Prop :=
  ∀ x v, inner ℝ (F 0 x) v = inner ℝ (B x) v

/-- E22. Force changes linearly with squared frequency. -/
def E22 (F : ℝ → E → E) : Prop :=
  ∀ u, 0 ≤ u → ∀ x v, inner ℝ (F 0 x - F u x) v = u * inner ℝ x v

/-- Work and force readings on the same system. -/
def WorkCalibration (B : E →ₗ[ℝ] E) (W : E → ℝ) (F : ℝ → E → E) : Prop :=
  E20 B W ∧ E21 B F ∧ E22 F
end

section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- E23. The response solves the equilibrium equation. -/
def E23 (H : W →L[ℝ] W) (R : V →L[ℝ] W) (B : V →L[ℝ] W) : Prop :=
  ∀ x, H (R x) = B x

/-- E24. The heavy operator obeys a lower norm bound. -/
def E24 (K : ℝ) (H : W →L[ℝ] W) : Prop :=
  ∀ z, K * ‖z‖ ≤ ‖H z‖

/-- E25. The coupling gain product is bounded by one. -/
def E25 (A : W →L[ℝ] V) (B : V →L[ℝ] W) : Prop :=
  ‖A‖ * ‖B‖ ≤ 1

structure HeavyResponse (K : ℝ) (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W) : Prop where
  equilibrium : E23 H R B
  work : E24 K H
  gains : E25 A B
end

/-! ## Signals and local fields -/

section
open PremiseLinks LabInterference LocalPairs
open scoped NNReal

open FieldLocality
variable {Frame Site Link E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Experiment Frame Site Link) (K : Controls Site E)

/-- E26. A changed binary probability witnesses a link. -/
def E26 : Prop :=
  ∀ p q, ∀ r ∈ T.records p q, r.1 ≠ r.2 → Connects T p q

/-- E27. A fringe probability can witness a link even when the
laboratory does not list it in its binary record table. -/
def E27 : Prop :=
  ∀ p q, ∀ U ∈ K.gates p, ∀ V ∈ K.gates q, ∀ x : E, x ≠ 0 →
    ∀ z : ℂ, z = 1 ∨ z = Complex.I → phase V z (U x) ≠ phase V z x → Connects T p q

/-- Both detectors use the same spacetime records. -/
def FieldDetection : Prop := E26 T ∧ E27 T K
end

section
open Filter Topology PremiseLinks PulseCausality SpinStatistics
  FieldLocality Matrix

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open TaggedReadings

variable (R : Experiment Frame Site Link) (K : Controls Site G) (Ω : H)
  (D : (Fin 4 → ℝ) → ℂ) (κ lam : ℂ) (ε ζ : ℝ)

/-- E28. Simultaneity of the two sites. -/
def E28 (i : Frame) (p q : Site) : Prop := R.elapsed i p q = 0

/-- E29. Spatial separation in the same frame. -/
def E29 (i : Frame) (p q : Site) : Prop := 0 < (R.gap i p q : ℝ)

/-- E30. The remote operator has an adjoint on the given domain. -/
def E30 (b d : Module.End ℂ H) : Prop :=
  ∀ u v, inner ℂ u (b v) = inner ℂ (d u) v

/-- E31. Particle contribution in the chosen order. -/
def E31 (x : Fin 4 → ℝ) (a b : Module.End ℂ H) : Prop :=
  inner ℂ Ω (a (b Ω)) = (‖κ‖^2 : ℝ) * D x

/-- E32. Antiparticle contribution in the opposite order. -/
def E32 (x : Fin 4 → ℝ) (a b : Module.End ℂ H) : Prop :=
  inner ℂ Ω (b (a Ω)) = (ε * ‖lam‖^2 : ℝ) * D (-x)

/-- E33. A single local pulse can be approximated weakly. -/
def E33 (p : Site) (a : Module.End ℂ G) : Prop := Observables K p a

/-- Use the same tag splitting and the same two insertions for the
two ordered measurements. Each site must realize its own pulse. -/
def TaggedExperiment : Prop :=
  ∃ J : Tags H G, ∀ x, 0 < interval x →
    ∃ p q i, E28 R i p q ∧ E29 R i p q ∧
    ∃ a b d : Module.End ℂ H,
      E30 b d ∧ E31 Ω D κ x a b ∧ E32 Ω D lam ε x a b ∧
      E33 K p (J.flip a) ∧ E33 K q (J.remote ζ b)
end

/-! ## Mass and energy measurements -/

section
open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- E34. Disjoint spectral bins have countably additive counts. -/
def E34 (N : Set ℝ → ℝ≥0∞) : Prop :=
  BinCounts.Additive N

/-- E35. Compact spectral windows have finite counts. -/
def E35 (N : Set ℝ → ℝ≥0∞) : Prop :=
  ∀ K, IsCompact K → N K < ∞

/-- E36. The counter records no negative squared mass. -/
def E36 (N : Set ℝ → ℝ≥0∞) : Prop :=
  N (Iio 0) = 0

/-- Local finiteness and spectral support concern the actual counter.
An empty selection has count zero by finite additivity. -/
structure MassCounter (N : Set ℝ → ℝ≥0∞) : Prop where
  additive : E34 N
  finite : E35 N
  negative : E36 N
end

section
open MeasureTheory Set SpinFrame WightmanDomain GramCompletion
  TranslationAlgebra ConnectedSpectrum
open scoped ENNReal

/-- E37. Spectral amplitudes are measurable. -/
def E37 {T : Type*} (a : T → Four → ℂ) : Prop :=
  ∀ f, Measurable (a f)

/-- E38. The excitation counter respects constant lower comparisons. -/
def E38 {T : Type*} (N : Set ℝ → ℝ≥0∞) (a : T → Four → ℂ)
    (ν : T → Measure Four) : Prop :=
  ∀ f U, MeasurableSet U → ∀ s, MeasurableSet s → ∀ c,
    (∀ x ∈ s, c ≤ LehmannReadings.rate (a f) U x) →
      c * N s ≤ LehmannReadings.inBin (ν f) U s

/-- E39. The excitation counter respects constant upper comparisons. -/
def E39 {T : Type*} (N : Set ℝ → ℝ≥0∞) (a : T → Four → ℂ)
    (ν : T → Measure Four) : Prop :=
  ∀ f U, MeasurableSet U → ∀ s, MeasurableSet s → ∀ c,
    (∀ x ∈ s, LehmannReadings.rate (a f) U x ≤ c) →
      LehmannReadings.inBin (ν f) U s ≤ c * N s

/-- These are two inequalities for each bin and constant comparator.
The first meter measures the vacuum-subtracted excitation. -/
structure SpectralScan {T : Type*} (N : Set ℝ → ℝ≥0∞)
    (a : T → Four → ℂ) (ν : T → Measure Four) : Prop where
  measurable : E37 a
  lower : E38 N a ν
  upper : E39 N a ν

end

/-! ## Limits of laboratory histories -/

section
open Filter Topology MeasureTheory LaboratoryLimit LocalVacuum
  QuantumTheory HistoryStatistics

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [AddCommGroup F] [Module ℂ F]
  {systems : ℕ → StateCount.System}

open HistoryReadings

-- E40 Cauchy convergence of the measured refinements
/-- Uniformly fine resolutions of the same observable give Cauchy
readings. A summable error budget is one sufficient way to check this. -/
def E40 (read : A → ℕ → ℂ) : Prop :=
  ∀ a, CauchySeq (read a)

/-- E41. Absolute first moment of the complex spectral weight. -/
def E41 (μ : Measure ℝ) (w : ℝ → ℂ) : Prop :=
  Integrable (fun p => ‖w p‖ * |p|) μ

/-- E42. The energy of each compact window of finite count is a measured sample. -/
def E42 (samples : Set ℝ) (μ : Measure ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → μ K < ⊤ → (∫ p in K, p ∂μ) ∈ samples

/-- E43. Limit of the band-limited clock measurements. -/
def E43 (f : ℝ → ℂ) (μ : Measure ℝ) (w : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ p in Set.Icc (-(k:ℝ)) k,
    w p * SpectralUniqueness.wave p t ∂μ) atTop (𝓝 (f t))

/-- Counts and weights refer to one experiment. Integrability of a
representing weight follows from the moment and limit conditions. -/
def FrequencyWindows (samples : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (μ : Measure ℝ) (w : ℝ → ℂ), E41 μ w ∧
    E42 samples μ ∧ E43 f μ w
end

section
open TranslationSpectrum LocalVacuumCyclicity CyclicIsometry
open scoped InnerProductSpace

variable {P H B I J K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Data P H} {d : B → StrongDual ℝ P} {A : I → H →L[ℂ] H}
  {localOps : J → H →L[ℂ] H} {lab : K → H →L[ℂ] H} {Ω : H}

/-- E44. A source can be implemented with positive operational margin. -/
def E44 (A : I → H →L[ℂ] H) (localOps : J → H →L[ℂ] H) (room : J → ℝ) : Prop :=
  ∀ i, ∃ j, localOps j = A i ∧ 0 < room j

/-- E45. Composition can preserve the smaller operational margin. -/
def E45 (localOps : J → H →L[ℂ] H) (room : J → ℝ) : Prop :=
  ∀ j k, ∃ l, localOps l = (localOps j).comp (localOps k) ∧
  min (room j) (room k) ≤ room l

/-- E46. Translation by an available duration costs at most that much margin. -/
def E46 (D : Data P H) (d : B → StrongDual ℝ P) (localOps : J → H →L[ℂ] H)
    (room : J → ℝ) : Prop :=
  ∀ j b (t : ℝ), |t| < room j → ∃ k, room j - |t| ≤ room k ∧
  ∀ v, D.T (t • d b) (localOps j v) = localOps k (D.T (t • d b) v)

/-- Each interior source can be followed by another operation. The
available margin is measured in units of travel along the clock axes. -/
structure InteriorSources (D : Data P H) (d : B → StrongDual ℝ P)
    (A : I → H →L[ℂ] H) (localOps : J → H →L[ℂ] H) (room : J → ℝ) : Prop where
  source : E44 A localOps room
  combine : E45 localOps room
  transport : E46 D d localOps room

/-- E47. The source alphabet includes an idle operation. -/
def E47 (A : I → H →L[ℂ] H) : Prop :=
  ∃ i, A i = 1

/-- E48. Translated source words approximate the laboratory on its reference vector. -/
def E48 (D : Data P H) (d : B → StrongDual ℝ P) (A : I → H →L[ℂ] H)
    (lab : K → H →L[ℂ] H) (Ω : H) : Prop :=
  ∀ k, lab k Ω ∈ (Submodule.span ℂ
  (Set.range (fun w => InteriorReadings.run D d A w Ω))).topologicalClosure

/-- The global experiment includes the identity switch. Approximation by
translated interior sources is required on the reference vector only. -/
structure SourceApproximation (D : Data P H) (d : B → StrongDual ℝ P)
    (A : I → H →L[ℂ] H) (lab : K → H →L[ℂ] H) (Ω : H) : Prop where
  idle : E47 A
  dense : E48 D d A lab Ω

/-- E49. The reference preparation has positive weight at joint zero energy. -/
def E49 (D : Data P H) (d : B → StrongDual ℝ P) (x : H) : Prop :=
  0 < D.μ x (zeroBand d)
end

/-! ## Field components and paired pulses -/

section
open Filter Topology MeasureTheory LaboratoryLimit LocalVacuum
  HistoryReadings LorentzSpectrum ObserverSpectrum
open scoped ComplexConjugate

variable {A ι F E : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Lab A ι F} {n : ℕ}

open ComponentReadings (up down indices)

/-- E50. Source operators distinguish component labels. -/
def E50 (L : Lab A ι F) : Prop :=
  Function.Injective L.source

/-- E51. Reversal of a smearing is involutive. -/
def E51 (P : ComponentReadings.Panel ι F E n) : Prop :=
  Function.Involutive P.reverse

/-- E52. Taking the adjoint reverses a smeared source. -/
def E52 (L : Lab A ι F) (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i f, star (L.source i f) = L.source (P.adj i) (P.reverse f)

/-- E53. Adjunction preserves the multiset of free and paired indices. -/
def E53 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i, (indices P (P.adj i)).Perm (indices P i)

/-- E54. The measured momentum distribution has polynomial growth. -/
def E54 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i, SpectralBudgets.Growth (P.μ i)

/-- E55. Squared packet norm gives the integrated intensity. -/
def E55 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i f, Continuous f → HasCompactSupport f → ‖P.state i f‖^2 = ∫ p, (f p)^2 ∂P.μ i

/-- E56. Component boosts preserve squared norm. -/
def E56 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i x v, ‖P.boost i x v‖^2 = ‖v‖^2

/-- E57. Boost transport has the stated component gain. -/
def E57 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i x, 0 < x → ∀ f, Continuous f → HasCompactSupport f →
  P.state i (f ∘ change x) = Real.sqrt (x^(up P i)/x^(down P i)) • P.boost i x (P.state i f)

/-- E58. A component silent on the vacuum has finite bin integrals. -/
def E58 (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i, (∀ v, z.ket (L.source i v) = 0) → ∀ f (k : ℕ), IntegrableOn (fun p => ‖P.fourier f p‖^2)
  (Metric.closedBall 0 (k:ℝ)) (P.μ i)

/-- E59. Increasing momentum bins recover the measured second moment. -/
def E59 (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i f, Tendsto (fun k : ℕ =>
  ∫ p in Metric.closedBall 0 (k:ℝ), ‖P.fourier f p‖^2 ∂P.μ i) atTop
  (𝓝 (z.mean (star (L.source i f) * L.source i f)).re)

structure ComponentMeasurements (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop where
  distinguish : E50 L
  flip : E51 P
  reversal : E52 L P
  perm : E53 P
  budget : E54 P
  intensity : E55 P
  preserve : E56 P
  calibrated : E57 P
  finiteBin : E58 L z P
  read : E59 L z P

/-- E60. A nonzero component response can be measured. -/
def E60 (L : Lab A ι F) (z : State A) (i : ι) : Prop :=
  ∃ f, 0 < (z.mean (star (L.source i f) * L.source i f)).re

/-- E61. Longitudinal calibration of the pair of meters. -/
def E61 (J : SpacelikeSmearing.Test) (l r : SpectralBoost.Mom → ℂ) : Prop :=
  ∀ p, conj (l p) * r p = ∫ x, SpacelikeSmearing.wave 1 0 p x ∂J.σ

/-- E62. Real smearing of a probe. -/
def E62 (P : ComponentReadings.Panel ι F E n) (f : F) : Prop := P.reverse f = f

/-- E63. Separation is checked on each pair of support points. -/
def E63 (L : Lab A ι F) (f g : F) : Prop :=
  ∀ x ∈ L.support f, ∀ y ∈ L.support g,
    SpacelikeSmearing.box (y.2-x.2+(y.1-x.1), y.2-x.2-(y.1-x.1))

/-- E64. A single probe contributes half the Gaussian exponent. -/
def E64 (P : ComponentReadings.Panel ι F E n) (i : ι)
    (k : ℕ) (f : F) (l : SpectralBoost.Mom → ℂ) : Prop :=
  ∀ p : Four,
    let a := (1/((k:ℝ)+1)) • p.2
    let b := axis (up P i) (down P i) p
    P.fourier f p = (Real.exp (-‖a‖^2/2) : ℝ) * l b

/-- The same pair of probes satisfies the local tests at each resolution. -/
def SpacelikeProbes (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) (i : ι) : Prop :=
  E60 L z i ∧
  ∃ (J : SpacelikeSmearing.Test) (l r : SpectralBoost.Mom → ℂ),
    E61 J l r ∧ ∀ k : ℕ, ∃ f g,
      E62 P f ∧ E62 P g ∧ E63 L f g ∧
      E64 P i k f l ∧ E64 P i k g r
end

section
open Filter Topology Asymptotics TensorProduct PulseStatistics LocalPairs
  LabInterference ObserverSpectrum LaboratoryLimit LocalVacuum
  QuantumTheory QubitFromModel

variable {ι F H Frame Link : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {φ : InteractingStatistics.Field ι F H n}
    {ops : F → F → Gates (H ⊗[ℂ] H)}
    {S : FieldLocality.Experiment Frame (F × F) Link}

/-- E65. Paired pulse controls preserve inner products. -/
def E65 (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop :=
  ∀ f g, ∀ U ∈ ops f g, ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y

/-- E66. A paired scan resolves the difference of the two insertions. -/
def E66 (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop :=
  ∀ i j f g,
  let A := pair φ i j f g
  let B := pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g)
  PairReadings.quadratic (ops f g) (A-B)

/-- E67. A paired scan resolves the phase-shifted sum of the two insertions. -/
def E67 (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop :=
  ∀ i j f g,
  let A := pair φ i j f g
  let B := pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g)
  PairReadings.quadratic (ops f g) (Complex.I • (A+B))

structure PulseComparisons (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop where
  overlap : E65 ops
  difference : E66 φ ops
  sum : E67 φ ops

/-- E68. A bound on the difference suffices. Separate time and distance
estimates imply this by subtraction. An inactive port may have negative duration. -/
def E68 (S : FieldLocality.Experiment Frame (F × F) Link)
    (supp : F → Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ f a g b, ∃ i, S.elapsed i (f,a) (g,b) < 0 ∨
    ∃ p ∈ supp f ∪ supp a, ∃ q ∈ supp g ∪ supp b,
      c * S.elapsed i (f,a) (g,b) - (S.gap i (f,a) (g,b) : ℝ) ≤
        |p.1 - q.1| - |p.2 - q.2|
end

/-! ## Scalar field experiments -/

section
open WedgeWave WedgeTest WedgeDecay WedgeBoost WedgeCorrelation WeylVacuum
  MeasureTheory
open scoped Real ComplexConjugate ComplexOrder

/-- E69. A polynomial weight makes the scalar packet measure integrable. -/
def E69 (μ : Measure X) : Prop :=
  ∃ n : ℕ, Integrable (weight n) μ

/-- E70. Scalar intensity is the integrated squared amplitude. -/
def E70 (μ : Measure X) (read : (X → ℝ) → ℝ) : Prop :=
  ∀ f, Continuous f → HasCompactSupport f → read f = ∫ p, (f p)^2 ∂μ

/-- E71. Boosts preserve scalar intensity. -/
def E71 (read : (X → ℝ) → ℝ) : Prop :=
  ∀ s f, Continuous f → HasCompactSupport f → read (f ∘ boost s) = read f

/-- E72. A transverse half turn preserves scalar intensity. -/
def E72 (read : (X → ℝ) → ℝ) : Prop :=
  ∀ f, Continuous f → HasCompactSupport f → read (f ∘ transverse) = read f

/-- Equal intensity for each boosted pulse and each transverse half turn.
The gain of the detector is the same in these tests. -/
structure ScalarIntensity (μ : Measure X) (read : (X → ℝ) → ℝ) : Prop where
  budget : E69 μ
  intensity : E70 μ read
  boosted : E71 read
  turned : E72 read
end

section
open Filter Topology MeasureTheory TranslationSpectrum LocalVacuumCyclicity
  SpinFrame SpinStatistics HaagRigidity
open scoped InnerProductSpace

variable {T R Q : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup Q] [Module ℝ Q] {m : ℝ}

open SliceReadings

-- E73 Spanning property of the time slice sources
def E73 (P : Pulses T R Q) (m : ℝ) : Prop :=
  Submodule.span ℝ (Set.range (wave P m) ∪ Set.range P.value ∪ Set.range P.velocity) = ⊤

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : Pulses T R Q}

/-- E74. Finite samples converge to the specified distant reading. -/
def E74 (G : Grid) (f : Four → ℂ) (y : ℂ) : Prop :=
  Tendsto (sample G f) atTop (𝓝 y)

/-- E75. The sampling grid resolves the integrand almost everywhere. -/
def E75 (G : Grid) (f : Four → ℂ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun n => row G f n x) atTop (𝓝 (f x))

/-- E76. One integrable envelope dominates all samples. -/
def E76 (G : Grid) (f : Four → ℂ) : Prop :=
  ∃ b, Integrable b μ ∧ ∀ n, ∀ᵐ x ∂μ, ‖row G f n x‖ ≤ b x

structure DistantSamples (G : Grid) (f : Four → ℂ) (y : ℂ) : Prop where
  limit : E74 G f y
  resolved : E75 G f
  bound : E76 G f
end

section
open Filter Set Topology MeasureTheory SchwarzschildPackets
open scoped Real ContDiff

open ScalarPatches
variable {R : ℝ} {o : Event}

/-- E77. Finiteness of the regulated term. Finiteness of the
smooth term follows separately from compact supports. -/
def E77 (L : Lens R o) : Prop :=
  ∀ f g : Test, tsupport f ⊆ L.box → tsupport g ⊆ L.box →
    ∀ n, Integrable (amplitude f g (regulated L (size n))) ((measure R).prod (measure R))

/-- E78. The same remainder describes every pair of test functions. -/
def E78 (L : Lens R o) (a : Levels) : Prop :=
  ∀ f g : Test, tsupport f ⊆ L.box → tsupport g ⊆ L.box →
    Tendsto (fun n => a n f g - smear R f g (regulated L (size n))) atTop
      (𝓝 (smear R f g L.H))

/-- E79. Localized samples at a timelike pair test the pointwise residual. -/
def E79 (L : Lens R o) (a : Levels) : Prop :=
  ∀ p ∈ L.box, physical p → ∀ q ∈ L.box, physical q → L.σ (p,q) < 0 →
    ∀ n, ∃ f g : Test, localized R p n f ∧ localized R q n g ∧ ∀ᶠ k in atTop,
      dist (a k f g - pole L (p,q)) (L.H (p,q)) ≤ size n

/-- All three readings use a common local lens. -/
structure PatchCalibration (L : Lens R o) (a : Levels) : Prop where
  regulator : E77 L
  residual : E78 L a
  points : E79 L a

def PatchCoverage (R : ℝ) (a : Levels) : Prop :=
  ∀ o, physical o → ∃ L : Lens R o, PatchCalibration L a
end

/-! ## Scattering in transformed frames -/

section
open Filter Topology SoftShell TreePoles Emission HigherSpin ScatteringReadings
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Forces QEDScattering
open scoped NNReal

/-- E80. The external momenta lie on the specified mass shells. -/
def E80 (k : Labels ι) : Prop :=
  ∀ i, minkowski (k.p i) (k.p i) = -(k.m i)^2

/-- E81. Each external leg has an incoming or outgoing sign. -/
def E81 (k : Labels ι) : Prop :=
  ∀ i, k.s i = 1 ∨ k.s i = -1

/-- E82. External momenta are transverse to the chosen null hyperplane. -/
def E82 (k : Labels ι) : Prop :=
  ∀ i, minkowski (k.p i) Gauge.q ≠ 0

/-- E83. One hard event differs from the no-signal reading. -/
def E83 (r : Readings) : Prop :=
  ∃ b, r none b ≠ 1/2

/-- E84. The external kinetic operators are differentiable at zero. -/
def E84 (d : Data X Y) : Prop :=
  ∀ i, DifferentiableAt ℝ (d.D i) 0

/-- E85. The selected output vanishes on the unshifted kinetic range. -/
def E85 (d : Data X Y) : Prop :=
  ∀ i x, d.P i (d.D i 0 x) = 0

/-- E86. Each preparation extends continuously along its mass shell. -/
def E86 (k : Labels ι) (d : Data X Y) : Prop :=
  ∀ i, ∃ U : Four → X i, ContinuousAt U 0 ∧ U 0 = d.u i ∧
      ∀ᶠ l in 𝓝 0, minkowski (k.p i + l) (k.p i + l) = minkowski (k.p i) (k.p i) →
        d.D i l (U l) = 0

/-- E87. The external kinetic operator is twice smooth on the measured ray. -/
def E87 (k : Labels ι) (d : Data X Y) : Prop :=
  ∀ i, ContDiffAt ℝ 2 (fun t : ℝ => d.D i (t • k.s i • k.q)) 0

/-- E88. The probe has a positive sensitivity bound. -/
def E88 {W : Type*} [inst : NormedAddCommGroup W] (probe : ℝ → W → W) : Prop :=
  ∃ K : ℝ≥0, ∀ x, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖x‖ ≤ K * ‖probe h x‖

/-- E89. A probe correction can halve the error at any target. -/
def E89 {W : Type*} [inst : NormedAddCommGroup W] (probe : ℝ → W → W) : Prop :=
  ∀ w, ∃ x, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖w - probe h x‖ ≤ ‖w‖ / 2

/-- E90. The longitudinal readings are continuous at zero transfer. -/
def E90 (d : Data X Y) : Prop :=
  ∀ i a, ContinuousAt (fun l => d.J i l (vec a)) 0

/-- E91. The longitudinal current satisfies the measured Ward relation. -/
def E91 (k : Labels ι) (j : ℕ) (d : Data X Y) : Prop :=
  ∀ i, ∃ ρ : Four → X i, ContinuousAt ρ 0 ∧
      ρ 0 = (k.g i * mink (vec (k.p i)) pol ^ j) • d.u i ∧
      ∀ᶠ l in 𝓝 0, d.J i l (vec l) = d.D i l (ρ l)

/-- E92. The polarized source is differentiable at zero transfer. -/
def E92 (d : Data X Y) : Prop :=
  ∀ i, DifferentiableAt ℝ (fun a => d.J i a pol) 0

/-- E93. The measured branch solves the internal equation locally. -/
def E93 (d : Data X Y) : Prop :=
  ∀ᶠ a in 𝓝 (0,0,d.u), d.F (a,d.branch a) = 0

/-- E94. The measured branch is continuous at the reference input. -/
def E94 (d : Data X Y) : Prop :=
  ContinuousAt d.branch (0,0,d.u)

/-- E95. The internal equation is twice smooth at the reference point. -/
def E95 (d : Data X Y) : Prop :=
  ContDiffAt ℝ 2 d.F ((0,0,d.u),d.branch (0,0,d.u))

/-- E96. The detector is twice smooth at the reference point. -/
def E96 (d : Data X Y) : Prop :=
  ContDiffAt ℝ 2 d.read ((0,0,d.u),d.branch (0,0,d.u))

/-- E97. Undriven calibration agrees with the hard multilinear amplitude. -/
def E97 (d : Data X Y) : Prop :=
  ∀ᶠ u in 𝓝 d.u, d.value (0,0,u) = d.H u

/-- E98. The two hard-event readings decode to the reference value. -/
def E98 (d : Data X Y) (r : Readings) : Prop :=
  decode r none = d.value (0,0,d.u)

/-- E99. The trial starts at the measured external state. -/
def E99 (d : Data X Y) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), d.trial t 0 = d.u

/-- E100. The small-drive kinetic residual tends to the source. -/
def E100 (k : Labels ι) (d : Data X Y) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      Tendsto (fun z : ℝ => z⁻¹ • d.D i (t • k.s i • k.q) (d.trial t z i - d.u i))
        (𝓝[≠] 0) (𝓝 (d.J i (t • k.s i • k.q) pol))

/-- E101. The reported response agrees locally with the driven trial. -/
def E101 (d : Data X Y) (r : Readings) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), output r t =ᶠ[𝓝 0] fun z => d.value (t,z,d.trial t z)

/-- One experimental run. The same two probe properties apply to each
external frequency sweep and to the internal perturbation. -/
structure ScatteringRun (k : Labels ι) (j : ℕ) (d : Data X Y) (r : Readings) : Prop where
  smooth : E84 d
  annihilate : E85 d
  states : E86 k d
  ray : E87 k d
  lineBound : ∀ i, E88 (sweep (d.D i) (d.P i) (k.s i • k.q))
  lineCorrect : ∀ i, E89 (sweep (d.D i) (d.P i) (k.s i • k.q))
  regular : E90 d
  longitudinal : E91 k j d
  smoothSource : E92 d
  equilibrium : E93 d
  follows : E94 d
  equation : E95 d
  detector : E96 d
  insideBound : E88 (kick d.F (0,0,d.u) (d.branch (0,0,d.u)))
  insideCorrect : E89 (kick d.F (0,0,d.u) (d.branch (0,0,d.u)))
  baseline : E97 d
  hard : E98 d r
  initial : E99 d
  response : E100 k d
  output : E101 d r

/-- The reference direction is fixed by the experiment coordinates.
Its null norm is a theorem. Only the reference hard event must be seen. -/
structure ScatteringFrames (k : Labels ι) (j : ℕ)
    (d : ℝ × ℝ → Data X Y) (r : ℝ × ℝ → Readings) : Prop where
  mass : E80 k
  sign : E81 k
  away : E82 k
  detected : E83 (r (0,0))
  run : ∀ f, ScatteringRun (k.reference.move f) j (d f) (r f)
end

/-! ## Electromagnetic measurements -/

section
open Matrix CoordinateChange Forces LocalInertial PhotonCalibration
  PhotonEnergy PhotonFromStability Filter Topology Set

open VectorReadings

-- E102 Small surface flux as the measured current
/-- Flat, orthonormal frame. The signed difference of opposite face
readings per unit separation approaches the measured current. -/
def E102 (J : Probe) : Prop :=
  ∀ F : Profile, Skew F → (∀ a, F a 0 = F 0 0) →
    (∀ a i j, DifferentiableAt ℝ (fun t => F a t i j) 0) →
    ∀ b, Tendsto (VectorReadings.flux F b) (𝓝[≠] 0) (𝓝 (J F b))
end

section
open Matrix Set Forces VectorReadings PhotonEnergy PhotonStability
  PhotonFromStability PhotonAction PhotonElimination MassiveResponse

open LightReadings

-- E103 Detection at arbitrarily long wavelengths
/-- A fixed detector threshold can be met at arbitrarily long wavelengths.
Neither the potentials nor the heavy response are prescribed. -/
def E103 (J : Probe) (M g b d u v : ℝ) : Prop :=
  Threshold (response J) M g b d u v
end

section
open MeasureTheory Filter Topology Matrix SpinFrame MaxwellModes
  FieldPolynomials PhotonField SpinPoincare
open scoped SchwartzMap

open MaxwellReadings

/-- E104. Emission measures the on-shell Fourier amplitude. -/
def E104 (D : Detector) : Prop :=
  ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p

/-- E105. Absorption pairs with the opposite chiral amplitude. -/
def E105 (D : Detector) : Prop :=
  ∀ f y, D.absorb f y =
  ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ

/-- E106. Spin transport preserves the test strength pairing. -/
def E106 (D : Detector) : Prop :=
  ∀ g f b x, (spin g b)ᵀ * matrixAt (D.change g f) b (event g x) * spin g b =
  matrixAt f b x

/-- E107. Wave readings are supported on causally related occupied points. -/
def E107 (f g : MaxwellReadings.Test) (r : ℕ → Four × Four → ℂ) : Prop :=
  ∀ n p, r n p ≠ 0 → occupied f p.1 ∧ occupied g p.2 ∧
    SpinStatistics.interval (p.1-p.2) ≤ 0

/-- E108. Integrated wave readings converge to the antisymmetric detector signal. -/
def E108 (D : Detector) (f g : MaxwellReadings.Test) (r : ℕ → Four × Four → ℂ) : Prop :=
  Tendsto (fun n => ∫ p, r n p) atTop (𝓝 (D.absorb f (D.emit g) - D.absorb g (D.emit f)))

/-- A frame comparison uses the same vacuum and mode superposition
and the same reference offset in both frames. The support and convergence
tests use the same wave observations. -/
structure PhotonReadings (D : Detector) : Prop where
  emission : E104 D
  absorption : E105 D
  strength : E106 D
  frames : Axioms.A22 (frameReadout D)
  wave : ∀ f g, ∃ r : ℕ → Four × Four → ℂ,
      E107 f g r ∧ E108 D f g r
end

/-! ## The measured particle family -/

section
open Charges ChiralCharges

open FamilyReadings

/-- E109. Every measured multiplet has a colour state. -/
def E109 (l : List Kind) : Prop :=
  ∀ k ∈ l, 0 < k.colours

/-- E110. Every measured multiplet has a weak component. -/
def E110 (l : List Kind) : Prop :=
  ∀ k ∈ l, 0 < k.partners

/-- E111. Each multiplet has one of the two handedness signs. -/
def E111 (l : List Kind) : Prop :=
  ∀ k ∈ l, k.hand = 1 ∨ k.hand = -1

/-- E112. The magnitude of each measured third component is at most one half. -/
def E112 (l : List Kind) : Prop :=
  ∀ k ∈ l, ∀ i < k.partners, |third k i| ≤ 1 / 2

/-- E113. Weak transitions occur only in left-handed multiplets. -/
def E113 (l : List Kind) : Prop :=
  ∀ k ∈ l, responds k → k.hand = 1

/-- E114. The family has fifteen measured states. -/
def E114 (l : List Kind) : Prop :=
  (scan l).length = 15

/-- E115. One left-handed weak multiplet is colourless. -/
def E115 (l : List Kind) : Prop :=
  (colourless (transitions (leftKinds l))).length = 1

/-- E116. The two scans pair up to a possible unmatched upper colourless state. -/
def E116 (l : List Kind) : Prop :=
  (scan (leftKinds l)).Perm (scan (rightKinds l)) ∨
  ∃ k ∈ leftKinds l, k.colours = 1 ∧ responds k ∧
    (scan (leftKinds l)).Perm (upper k :: scan (rightKinds l))

/-- E117. There is no removable opposite-handed singlet pair. -/
def E117 (l : List Kind) : Prop :=
  Minimal l

/-- Measurements on one minimal chiral family. -/
structure FamilyScan (l : List Kind) : Prop where
  colours : E109 l
  partners : E110 l
  hand : E111 l
  bound : E112 l
  weak : E113 l
  total : E114 l
  uncoloured : E115 l
  flips : E116 l
  minimal : E117 l

end

/-! ## Interaction measurements -/

section
open Set ActionBasis ActionSeries SpinorContractions

open ActionReadings
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- E118. A spin-frame scan balances the two diagonal weights. -/
def E118 (w : Word) : Prop :=
  ActionCovariance.balanced w

/-- E119. A lone two-form with scalar spectators has no detected component. -/
def E119 (w : Word) : Prop :=
  ¬ loneStrength w

/-- E120. Charge rotations preserve the calibrated unit signal. -/
def E120 (q r : ℝ) (w : Word) : Prop :=
  ∀ θ, same (ChiralMeasure.rotation (charge q r w) θ) 1

/-- Common comparisons for vertices and nonzero coefficients. -/
structure VertexTests (q r : ℝ) (w : Word) : Prop where
  spin : E118 w
  single : E119 w
  phase : E120 q r w

/-- E121. Derivatives of a detected coefficient act on fields. -/
def E121 (P : Word → M) : Prop :=
  ∀ w, P w ≠ 0 → acts w

/-- E122. A blank coefficient has zero signal. -/
def E122 (eval : Word → M → ℂ) : Prop :=
  ∀ w, same (eval w 0) 0

/-- E123. Reversing a Yukawa vertex conjugates its reading. -/
def E123 (P : Word → M) (eval : Word → M → ℂ) : Prop :=
  ∀ w ∈ yukawa, same (eval (bar w) (P (bar w))) (star (eval w (P w)))

/-- In a local expansion the blank coefficient is read against zero.
Reversing a Yukawa channel keeps the first quadrature and reverses
the sign of the second. -/
structure CoefficientReadings (P : Word → M) (eval : Word → M → ℂ)
    (q r : ℝ) : Prop where
  attached : E121 P
  resolved : ∀ w, P w ≠ 0 → VertexTests q r w
  blank : E122 eval
  reverse : E123 P eval

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- E124. A driven vertex has at least one field. -/
def E124 (vertex : ι → Word) : Prop :=
  ∀ i, Nonempty (Fin (fields (vertex i)))

/-- E125. Source readouts add under superposition. -/
def E125 (out : ι → E → ℂ) : Prop :=
  ∀ i x y, same (out i (x+y)) (out i x + out i y)

/-- E126. The signal along each one-dimensional drive is measurable. -/
def E126 (out : ι → E → ℂ) : Prop :=
  ∀ i x, Measurable fun t : ℝ => out i (t • x)

/-- Test the separate vertices before summing their contributions.
Compare the readout on a combined drive with the sum of the two
readings, and scan the intensity of each drive measurably. -/
structure SourceReadings (vertex : ι → Word) (out : ι → E → ℂ)
    (q r : ℝ) : Prop where
  field : E124 vertex
  resolved : ∀ i, VertexTests q r (vertex i)
  add : E125 out
  scan : E126 out
end

section
open Matrix YukawaSpectrum GaugeMasses Filter Topology
open scoped ComplexOrder

open WeakReadings

/-- E127. The weak vacuum doublet is nonzero. -/
def E127 (vac : WeakDoublet.Vec) : Prop :=
  vac ≠ 0

/-- E128. The weak drive has a nonzero response. -/
def E128 (weak : ℝ → ℝ) : Prop :=
  weak 1 ≠ 0

/-- E129. The weak drive has constant gain. -/
def E129 (weak : ℝ → ℝ) : Prop :=
  ∀ r, weak r = weak 1 * r

/-- E130. The hypercharge drive has constant gain. -/
def E130 (hyper : ℝ → ℝ) : Prop :=
  ∀ r, hyper r = hyper 1 * r

/-- E131. Distinct quark modes can be separated by a threshold. -/
def E131 (F : Fin 3 → Vertex) : Prop :=
  ∀ k : Fin 3, k ≠ 2 → resolved (table (F k))

structure WeakSector (vac : WeakDoublet.Vec) (weak hyper : ℝ → ℝ)
    (F : Fin 3 → Vertex) : Prop where
  vacuum : E127 vac
  coupled : E128 weak
  weakGain : E129 weak
  hyperGain : E130 hyper
  quarks : E131 F

open NeutralDecay InvisibleMixing

/-- E132. The neutral parent has positive mass. -/
def E132 (M : ℝ) : Prop :=
  0 < M

/-- E133. The mixing map preserves norm. -/
def E133 {n : ℕ} (T : Vec n →ₗ[ℂ] Vec n) : Prop :=
  ∀ x, ‖T x‖ = ‖x‖

/-- E134. Each neutral channel rate is weighted by its squared amplitude. -/
def E134 {n : ℕ} (s : Finset (Fin n)) (T : Vec n →ₗ[ℂ] Vec n) (M c : ℝ)
    (rate : ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ i j,
    rate ε i j = Complex.normSq (((amplitudes T)ᴴ * project s * amplitudes T) i j) * events M c ε axial

/-- A common resolution and relativistic phase-space weights. Each
channel is read before the inclusive sum, with no condition on the
total rate. -/
structure NeutralCounts {n : ℕ} (s : Finset (Fin n)) (T : Vec n →ₗ[ℂ] Vec n)
    (M c : ℝ) (rate : ℝ → Fin n → Fin n → ℝ) : Prop where
  positive : E132 M
  preserve : E133 T
  counts : E134 s T M c rate
end

/-! ## The metric response and its generators -/

section
open WeakField VariationalResponse Forces Matrix Filter Topology Set

open MetricReadings

/-- E135. The decoder recovers a transformed reference drive. -/
def E135 (D : Device) (p : Tests) (decode : ℝ → ℝ) : Prop :=
  ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
    decode (p false (L,k,h,t) (i,j)) = push L (change D k h t) i j

/-- E136. The same decoder recovers the drive in the new frame. -/
def E136 (D : Device) (p : Tests) (decode : ℝ → ℝ) : Prop :=
  ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
    decode (p true (L,k,h,t) (i,j)) = change D (L *ᵥ k) (push L h) t i j

/-- E137. At nonzero momentum the drive is differentiable at zero amplitude. -/
def E137 (D : Device) : Prop :=
  ∀ k, k ≠ 0 → DifferentiableAt ℝ (D k) 0

/-- E138. The response has five joint derivatives at the origin. -/
def E138 (D : Device) : Prop :=
  ContDiffAt ℝ 5 (Function.uncurry D) (0,0)

/-- E139. On symmetric drives the skew response has at most quadratic size. -/
def E139 (D : Device) : Prop :=
  ∀ k h, Sym h → ∀ i j, QuadraticError (fun t => skew i j (change D k h t))

/-- E140. On symmetric drives the flux imbalance has at most quadratic size. -/
def E140 (D : Device) : Prop :=
  ∀ k h, Sym h → ∀ j, QuadraticError (fun t => MetricReadings.flux k j (change D k h t))

/-- A weak metric experiment. The two settings compare
a transformed measurement and a measurement in the transformed frame
using a common decoding of the two settings. The two balance tests
bound errors on finite drives, before taking a derivative. -/
structure MetricExperiment (D : Device) (p : Tests) : Prop where
  drive : E137 D
  smooth : E138 D
  calibrated : ∃ decode, E135 D p decode ∧ E136 D p decode
  order : E139 D
  balance : E140 D
end

section
open WeakField MetricReadings VariationalResponse Forces
  GravitonMomentum MeasureTheory Set
open scoped InnerProductSpace

-- E141 Spectrum of a common packet clock
/-- Packet spectroscopy. The same generator resolves all packets.
Only time translations of each packet are calibrated. -/
def E141 {G : Type*} (s : G → Set ℝ) (K : Symbol) : Prop :=
  ∃ g, WaveReadings.ClockSupport K (s g)
end

/-! ## Transport and reaction rates -/

section
open MeasureTheory Filter Topology Real Set BoltzmannCollision BoltzmannCurrent

open FlightReadings

variable {P : Type*} [MeasurableSpace P]

/-- E142. The cell entropy reading is measurable near the observation. -/
def E142 (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun q => w q * entropy (F r q)) μ

/-- E143. Cell populations are locally positive. -/
def E143 (μ : Measure P) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  nearby μ t (fun q r => 0 < F r q)

/-- E144. Cell populations are locally differentiable. -/
def E144 (μ : Measure P) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  nearby μ t (fun q r => DifferentiableAt ℝ (fun x => F x q) r)

/-- E145. One integrable envelope bounds the weighted cell readings. -/
def E145 (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  ∃ b : P → ℝ, Integrable b μ ∧ nearby μ t (fun q r =>
    |w q| * (1 + |log (F r q)|) * (F r q + |deriv (fun x => F x q) r|) ≤ b q)

structure CellReadings (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop where
  value : E142 μ w F t
  positive : E143 μ F t
  smooth : E144 μ F t
  envelope : E145 μ w F t

/-- E146. All colliding populations are positive at the observation. -/
def E146 (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ q, 0 < f x q

/-- E147. Total momentum agrees before and after a collision. -/
def E147 (ν : Measure (Channel P)) (p : P → Four) : Prop :=
  ∀ᵐ a ∂ν, p a.1.1 + p a.1.2 = p a.2.1 + p a.2.2

/-- E148. The net logarithmic event count is integrable. -/
def E148 (ν : Measure (Channel P)) (f : Four → P → ℝ) (x : Four) : Prop :=
  let φ := fun q => -log (f x q)
  Integrable (fun a => event (f x) φ a + event (f x) φ a.swap) ν

/-- E149. Weighted flight readings are measurable at each resolution. -/
def E149 (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    ∀ n, AEStronglyMeasurable (fun q => φ q * flight p f x n q) μ

/-- E150. One integrable envelope bounds all resolutions of the flight test. -/
def E150 (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    ∃ b : P → ℝ, Integrable b μ ∧ ∀ n, ∀ᵐ q ∂μ, ‖φ q * flight p f x n q‖ ≤ b q

/-- E151. Flight and collision counters agree in the fine-resolution limit. -/
def E151 (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    Tendsto (fun n => (∫ q, φ q * flight p f x n q ∂μ) -
      ∫ a, event (f x) φ a + event (f x) φ a.swap ∂ν) atTop (𝓝 0)

structure FlightExperiment (μ : Measure P) (ν : Measure (Channel P))
    (p : P → Four) (f : Four → P → ℝ) (x : Four) : Prop where
  positive : E146 f x
  elastic : E147 ν p
  cells : ∀ i, CellReadings μ (fun q => p q i) (line f x i) 0
  logCounts : E148 ν f x
  measurable : E149 μ ν p f x
  bounded : E150 μ ν p f x
  compare : E151 μ ν p f x
end

section
open Filter Topology Real PairFreezeOut

open BathReadings

/-- E152. The freeze-out scan starts at inverse temperature at least three. -/
def E152 (s : ℝ) : Prop :=
  3 ≤ s

/-- E153. The bath occupation scale is positive. -/
def E153 (b : ℝ) : Prop :=
  0 < b

/-- E154. The reaction rate is positive. -/
def E154 (r : ℝ) : Prop :=
  0 < r

/-- E155. The expansion scale is positive. -/
def E155 (h : ℝ) : Prop :=
  0 < h

/-- E156. The expansion rate is inversely proportional to squared inverse
temperature. -/
def E156 (H : ℝ → ℝ) (s h : ℝ) : Prop :=
  ∀ x ≥ s, H x * x^2 = h

/-- E157. Initial abundance is nonnegative. -/
def E157 (Y : ℝ → ℝ) (s : ℝ) : Prop :=
  0 ≤ Y s

/-- E158. Forward and reverse counts agree at loading. -/
def E158 (Y : ℝ → ℝ) (s b r : ℝ) : Prop :=
  forward Y r s = backward r b s

/-- E159. The short-flight discrepancy tends to zero. -/
def E159 (Y H : ℝ → ℝ) (s b r : ℝ) : Prop :=
  ∀ x ≥ s, Tendsto (error Y H r b x) (𝓝[≠] 0) (𝓝 0)

structure BathExperiment (Y H : ℝ → ℝ) (s b r h : ℝ) : Prop where
  start : E152 s
  occupation : E153 b
  reaction : E154 r
  clock : E155 h
  expansion : E156 H s h
  initial : E157 Y s
  loading : E158 Y s b r
  flights : E159 Y H s b r
end

section
open Set MeasureTheory Filter Topology Real FlightReadings
  LightSheets Raychaudhuri MetricLightSheets RayTransport Rays EinsteinSheet
  GasLightSheet GasFlux
open Curvature (SmoothFn smoothD)
open scoped Matrix.Norms.Operator NNReal
open Scales

variable {P : Type*} [MeasurableSpace P] {a : Arc}

/-- E160. The measured logarithmic cut bounds the initial populations from below. -/
def E160 (μ : Measure P) (F : ℝ → P → ℝ) (b : ℝ≥0) : Prop :=
  ∀ᵐ q ∂μ, exp (-(b : ℝ)) ≤ F 0 q

/-- E161. The initial weighted count fits the contraction budget. -/
def E161 (μ : Measure P) (p : P → BoltzmannCollision.Four)
    (F : ℝ → P → ℝ) (e : Extension a) (c : ℝ) (b : ℝ≥0) : Prop :=
  (1+(b : ℝ)) * (∫ q, weight p q * F 0 q ∂μ) ≤
    -expansion (metricOptics e).J (metricOptics e).V c / (4 * (newtonLength * actionLength))

/- Apply the heat and area observations to first-order expansion and
zeroth-order gas flux on each null tangent pencil. This specifies the
experimental domain and the quarter-area coefficient explicitly. -/
/-- E162. The cut is strictly inside the measured ray segment. -/
def E162 (e : Extension a) (c : ℝ) : Prop :=
  c ∈ Ioo 0 e.stop

/-- E163. Gas momenta lie on the measured mass shell. -/
def E163 (p : P → BoltzmannCollision.Four) (m : ℝ) : Prop :=
  GasFlux.shell p m

/-- E164. Second moments of the gas are finite in the interior. -/
def E164 (μ : Measure P) (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ)
    (e : Extension a) (c : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 (e.stop-c), ∀ i j, Integrable
  (fun q => lower (p q) i * lower (p q) j * F t q) μ

/-- E165. Short occupation increments satisfy the flux bound. -/
def E165 (μ : Measure P) (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ)
    (e : Extension a) (c : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 (e.stop-c), ∀ᵐ q ∂μ, GasReadings.increments p F actionLength t q

/-- E166. The initial particle count is measurable. -/
def E166 (μ : Measure P) (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ) : Prop :=
  AEStronglyMeasurable (fun q => weight p q * F 0 q) μ

end

/-! ## Horizon geometry and heat -/

section
open MeasureTheory Set NoetherPotential CovariantDensity
  PalatiniDensity BifurcationCharge

variable {A X : Type*} [CommRing A] [Algebra ℝ A] [MeasurableSpace X]

/-- E167. The two measured metric matrices are inverses. -/
def E167 (p : Patch A) : Prop :=
  p.g * p.gi = 1

/-- E168. The surface metric is symmetric. -/
def E168 (p : Patch A) : Prop :=
  p.g.transpose = p.g

/-- E169. The measured volume density at the centre is one. -/
def E169 (p : Patch A) : Prop :=
  p.ev p.v = 1

/-- E170. The inverse metric at the centre agrees with the calibrated frame. -/
def E170 (p : Patch A) : Prop :=
  ∀ i j, p.ev (p.gi i j) = Horizon.eta i j

/-- E171. The generator vanishes at the centre. -/
def E171 (p : Patch A) : Prop :=
  ∀ i, p.ev (p.ξ i) = 0

/-- E172. The first derivative of the generator is the measured normal boost. -/
def E172 (p : Patch A) (rate : ℝ) : Prop :=
  ∀ i j, p.ev (p.D.d j (p.ξ i)) =
  StationaryGeometry.boost rate (Pi.single j 1) i

/-- E173. Metric variations agree with their boundary work. -/
def E173 (p : Patch A) (G c Λ : ℝ) : Prop :=
  SurfaceReadings.balanced p.D id (theory p G c Λ 0).tensor

/-- E174. Connection variations agree with their boundary work. -/
def E174 (p : Patch A) (G c Λ : ℝ) : Prop :=
  SurfaceReadings.balanced p.D id (theory p G c Λ 0).conn

/-- E175. A coordinate change varies the density by its divergence. -/
def E175 (p : Patch A) (G c Λ : ℝ) : Prop :=
  let T := theory p G c Λ 0
  ∀ ξ, T.tensor.vary p.D (T.tensorLie ξ) + T.conn.vary p.D (CovariantDensity.lie p.D T.Γ ξ) =
    NoetherPotential.div p.D (fun i => T.L * ξ i)

structure SurfaceSite (p : Patch A) (G c Λ rate : ℝ) : Prop where
  inverse : E167 p
  symmetric : E168 p
  volume : E169 p
  rods : E170 p
  centre : E171 p
  change : E172 p rate
  tensor : E173 p G c Λ
  connection : E174 p G c Λ
  chart : E175 p G c Λ

/-- E176. At least one oriented normal boost has positive rate. -/
def E176 (rate : X → ℝ) : Prop :=
  ∃ x, 0 < rate x

/-- E177. Measured boost rates are parallel along connecting paths. -/
def E177 (rate : X → ℝ) : Prop :=
  ∀ x y, ∃ p : ℝ → X, p 0 = x ∧ p 1 = y ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => rate (p u)) 0 t

structure SurfaceExperiment (μ : Measure X) (F : X → Patch A)
    (G c Λ : ℝ) (rate : X → ℝ) : Prop where
  localTest : ∀ᵐ x ∂μ, SurfaceSite (F x) G c Λ (rate x)
  positive : E176 rate
  transport : E177 rate
end

section
open Filter Topology Real Set RadiationFluid Raychaudhuri

open HeatReadings

/-- E178. The radiation pressure coefficient is positive. -/
def E178 (P : Profile) : Prop :=
  0 < P.a

/-- E179. The fluid velocity is a unit timelike vector. -/
def E179 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1

/-- E180. The initial velocity is future directed. -/
def E180 (P : Profile) : Prop :=
  P.u 0 0 < 0

/-- E181. The temperature profile is differentiable. -/
def E181 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t

/-- E182. The velocity profile is differentiable. -/
def E182 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t

/-- E183. Relative temperature changes follow the integrated thermal clock. -/
def E183 (P : Profile) (ℏ L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, follows P.temp (HeatReadings.clock P ℏ) t

/-- E184. Relative frequency changes follow the integrated thermal clock. -/
def E184 (P : Profile) (ℏ L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, follows P.omega (HeatReadings.clock P ℏ) t

structure ThermalProfile (P : Profile) (ℏ L : ℝ) : Prop where
  coefficient : E178 P
  unit : E179 P L
  start : E180 P
  temperature : E181 P L
  velocity : E182 P L
  tempBound : E183 P ℏ L
  freqBound : E184 P ℏ L

open scoped NNReal

/-- E185. The observation lasts longer than the thermal period at the lower edge. -/
def E185 (ℏ L w : ℝ) : Prop :=
  ℏ < π * L * w

/-- E186. The thermal frequency stays above the measured lower edge. -/
def E186 (P : Profile) (L w : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t

/-- E187. Brightness at a later time is at most twice its earlier value. -/
def E187 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, ∀ u ∈ Ioo 0 t, brightness P t ≤ 2 * brightness P u

structure BrightnessWindow (P : Profile) (ℏ L : ℝ) : Prop where
  floor : ∃ w : ℝ≥0, E185 ℏ L w ∧ E186 P L w
  comparison : E187 P L

/-- E188. Population ratios are given by the measured Boltzmann factor. -/
def E188 (A : ℕ → RindlerReadings.Probe) (T : ℝ) : Prop :=
  ∀ n, ∃ j, ∀ i, (A n).p 0 j / (A n).p 0 i = exp (((A n).energy i - (A n).energy j)/T)

/-- E189. Probe information changes converge to the area response. -/
def E189 (A : ℕ → RindlerReadings.Probe) (S : ℝ) : Prop :=
  Tendsto (fun n => deriv (A n).info 0) atTop (𝓝 S)

/-- E190. Probe energy changes converge to the measured heat. -/
def E190 (A : ℕ → RindlerReadings.Probe) (Q : ℝ) : Prop :=
  Tendsto (fun n => deriv (A n).change 0) atTop (𝓝 Q)

/-- Compare area and heat on a common refinement of thermal probes. -/
def HeatComparison (ℏ η κ : ℝ) (θ F : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ A : ℕ → RindlerReadings.Probe,
    E188 A (ℏ * κ / (2 * π)) ∧
    E189 A (η * areaChange θ ε) ∧ E190 A (heat κ F ε)
end

section
open Filter Topology GaussianReadings ModularStrip MeasureTheory KillingReadings
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {F R : Type*} [AddCommGroup F] [Module ℝ F]

/-- E191. Level correlations are the Gram matrix of packet amplitudes. -/
def E191 (D : Lab F R) (n : ℕ) {μ : Measure Modes} (a : F → Packet μ) : Prop :=
  ∀ f g, D.level n f g = ⟪a f,a g⟫_ℂ

/-- E192. A time shift contributes the phase at the measured frequency. -/
def E192 (D : Lab F R) {μ : Measure Modes} (a : F → Packet μ) : Prop :=
  ∀ t f, a (D.shift t f) = SpectralCharacters.rotate (t • KillingReadings.frequency) (a f)

/-- E193. Exterior frequencies are nonnegative. -/
def E193 (μ : Measure HorizonModes.Mark) : Prop :=
  ∀ᵐ x ∂μ, 0 ≤ x.1

/-- E194. A half turn conjugates and attenuates the amplitude of each packet. -/
def E194 (μ : Measure HorizonModes.Mark) : Prop :=
  ∀ᵐ x ∂μ, ∀ i : Bool, (if i then x.2.2.1 else x.2.2.2) =
    HorizonModes.turn x * conj (if i then x.2.1.1 else x.2.1.2)

/-- E195. The exterior amplitude budget is integrable. -/
def E195 (μ : Measure HorizonModes.Mark) : Prop :=
  Integrable HorizonModes.budget μ

/-- E196. Finite exterior bands converge to the time signal. -/
def E196 (μ : Measure HorizonModes.Mark) (f : ℝ → ℂ) : Prop :=
  ∀ t, Tendsto (fun n : ℕ => ∫ x in Metric.closedBall 0 (n:ℝ), HorizonModes.read x t ∂μ)
    atTop (𝓝 (f t))

/-- E197. Level readings are measurable under real scaling of a test. -/
def E197 (D : KillingReadings.Lab F R) : Prop :=
  ∀ n f g, Measurable fun t : ℝ => D.level n (t • f) g

/-- E198. Equation pulses have zero self-correlation. -/
def E198 (D : KillingReadings.Lab F R) : Prop :=
  ∀ n r, D.level n (D.equation r) (D.equation r) = 0

/-- E199. Correlations converge locally uniformly along clock orbits. -/
def E199 (D : KillingReadings.Lab F R) : Prop :=
  ∀ f g, TendstoLocallyUniformly (fun n t => D.level n f (D.shift t g))
  (fun t => KillingReadings.entry D f (D.shift t g)) atTop

/-- The clock parameter is the negative of the normalized Killing time
divided by the inverse temperature in time units. -/
structure KillingPackets (D : KillingReadings.Lab F R) : Prop where
  packets : ∀ n, ∃ (μ : Measure Modes) (a : F → Packet μ),
      E191 D n a ∧ E192 D a
  real : E197 D
  free : E198 D
  controlled : E199 D
  half : ∀ f g : D.outside, ∃ μ, E193 μ ∧ E194 μ ∧
      E195 μ ∧ E196 μ (fun t => KillingReadings.entry D f (D.shift t g))
end

/-! ## Entropy flux, capture and storage -/

section
open Set Filter Topology MeasureTheory Real Shannon

open EntropyReadings

/-- E200. Individual logarithmic channel scores vary smoothly. -/
def E200 {n : ℕ} (u : ℝ → Fin (n+1) → ℝ) : Prop :=
  ∀ i, ContDiff ℝ 1 (fun x => u x i)

/-- E201. The entropy flux uses a common affine calibration of the channel entropy. -/
def E201 {n : ℕ} (s : ℝ → ℝ) (u : ℝ → Fin (n+1) → ℝ) (g b : ℝ) : Prop :=
  ∀ x, s x = g * shannon 1 (probabilities (u x)) + b

/-- E202. The measured deficit is the limit of scaled finite relative entropies. -/
def E202 (d : ℝ) : Prop :=
  ∃ (p : ℕ → Probe) (u : ℕ → ℝ),
    Tendsto (fun n => exp (u n) * ((p n).cost - (p n).change)) atTop (𝓝 d)

/-- E203. The reference response per unit step tends to its calibrated value. -/
def E203 (b : ℝ → ℝ) (k : ℝ) : Prop :=
  Tendsto b (𝓝[>] 0) (𝓝 k)

/-- The same deficit test is used on the initial cut, on interior steps,
for local production and along capture histories. -/
def Response (s : ℝ → ℝ) (x k : ℝ) : Prop :=
  ∃ b : ℝ → ℝ, E203 b k ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), E202 (h*b h - (s (x+h) - s x))

structure EntropyExperiment (s e : ℝ → ℝ) (θ G ℏ L : ℝ) : Prop where
  channels : ∃ (n : ℕ) (u : ℝ → Fin (n+1) → ℝ) (g b : ℝ),
    E200 u ∧ E201 s u g b
  cut : E202 (-θ / (4 * (G * ℏ)) - s 0)
  thin : ∀ x ∈ Ioo 0 L, Response s x (2 * π / ℏ * e x)
end

section
open Set Real Spacelike MeasureTheory

open StorageReadings

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ} {W : ℕ}

/-- E204. Each storage section lies on its measured ray segment. -/
def E204 (D : Sweep (Measure.count (α := X))) (r : X → Set ℝ) : Prop :=
  ∀ y, r y ⊆ Icc 0 (D.L y)

/-- E205. Each storage section is measurable. -/
def E205 (r : X → Set ℝ) : Prop :=
  ∀ y, MeasurableSet (r y)

/-- E206. The slice integral reports the entropy of a uniform tagged register. -/
def E206 (D : Sweep (Measure.count (α := X))) (r : X → Set ℝ) (W : ℕ) : Prop :=
  ∃ R : Register W, D.regionEntropy r = entropy R

/-- A bounded measurable storage region and its joint register reading. -/
structure StorageExperiment (D : Sweep (Measure.count (α := X)))
    (r : X → Set ℝ) (W : ℕ) : Prop where
  bounded : E204 D r
  measurable : E205 r
  read : E206 D r W
end

section
open Real MeasureTheory Filter Topology Set AreaCapacity EntropyReadings

/-- Apply the reference response test to the inverse horizon temperature. -/
def CaptureExperiment (R : Region) (G ℏ : ℝ) : Prop :=
  ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Ioo 0 M,
    Response p.entropy m (hawking G ℏ m)⁻¹
end

section
open Real Set AreaCapacity Shannon

open ShellReadings

open scoped NNReal

/-- E207. The loading history is available in the region. -/
def E207 (R : Region) {m : ℝ≥0} (p : Transfer m) : Prop :=
  R.available m p

/-- E208. The loaded horizon fits the area budget. -/
def E208 (G A : ℝ) (m : ℝ≥0) : Prop :=
  Scales.area G 1 m ≤ A

/-- E209. Loading transfers the entropy of the complete uniform record. -/
def E209 (W : ℕ) {m : ℝ≥0} (p : Transfer m) : Prop :=
  p.net = log W

/-- Use the same mass and transfer for each observation of a code. -/
def ShellExperiment (R : Region) (G A : ℝ) : Prop :=
  ∀ W, R.reads W → 0 < W → ∃ (m : ℝ≥0) (p : Transfer m),
    E207 R p ∧ E208 G A m ∧ E209 W p
end

/-! ## Paired light sheets and slab stresses -/

section
open Set Filter Topology MeasureTheory Spacelike LightSheets NullSlabFlux
  EntropyReadings

open SealedReadings SlabReadings
variable {X : Type} [Fintype X]

/-- E210. The current scan has positive length. -/
def E210 (L : ℝ) : Prop :=
  0 < L

/-- E211. The area-weighted entropy density is continuous. -/
def E211 (j : Current) : Prop :=
  Continuous j.u

/-- E212. The area-weighted longitudinal entropy current is continuous. -/
def E212 (j : Current) : Prop :=
  Continuous j.v

/-- E213. The time derivative of the weighted density is continuous. -/
def E213 (j : Current) : Prop :=
  Continuous (temporal j.u)

/-- E214. The spatial derivative of the weighted current is continuous. -/
def E214 (j : Current) : Prop :=
  Continuous (spatial j.v)

/-- E215. The transverse entropy divergence is continuous. -/
def E215 (j : Current) : Prop :=
  Continuous j.side

/-- E216. The weighted density is differentiable in time. -/
def E216 (j : Current) : Prop :=
  ∀ x, Differentiable ℝ (fun t => j.u (t,x))

/-- E217. The weighted current is differentiable along the beam. -/
def E217 (j : Current) : Prop :=
  ∀ t, Differentiable ℝ (fun x => j.v (t,x))

/-- E218. Longitudinal entropy flows forward in the sampled triangle. -/
def E218 (j : Current) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, 0 ≤ j.v (t,x)

/-- E219. The weighted current is at most the weighted density. -/
def E219 (j : Current) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, j.v (t,x) ≤ j.u (t,x)

/-- E220. The cut and the transported beam have equal area. -/
def E220 (j : Current) (B : Beam) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, j.area (x,x) = B.area x

/-- E221. The normal component agrees with the entropy flux on the cut. -/
def E221 (j : Current) (B : Beam) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, j.density (x,x) - j.flow (x,x) = B.s x

/-- E222. There is no longitudinal entropy flux through the terminal face. -/
def E222 (j : Current) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, j.v (t,L) = 0

/-- Current profiles and finite relative entropy readings on one ray. -/
structure CurrentScan (j : Current) (B : Beam) (L : ℝ) : Prop where
  length : E210 L
  density : E211 j
  flow : E212 j
  densityRate : E213 j
  flowRate : E214 j
  side : E215 j
  time : E216 j
  space : E217 j
  forward : E218 j L
  speed : E219 j L
  probe : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, E202 (j.withRates.production (t,x))
  area : E220 j B L
  normal : E221 j B L
  sealedEnd : E222 j L

/-- E223. The integrated transverse entropy flux sums to zero. -/
def E223 (j : X → Current) (L : X → ℝ) : Prop :=
  ∑ y, through (j y).side (L y) = 0

/-- Each ordered transfer is counted once at departure and once with
the opposite sign at arrival. A single side need not have zero flux. -/
structure ClosedArray (j : X → Current) (B : X → Beam) (L : X → ℝ) : Prop where
  rays : ∀ y, CurrentScan (j y) (B y) (L y)
  balance : E223 j L
end

section
open Real Set MeasureTheory Spacelike LightSheets NullSlabFlux
  Bekenstein BekensteinMass EntropyReadings

open SlabReadings

variable {X : Type} [Fintype X] {j k : X → Current} {B C : X → Beam} {L : ℝ}

/-- E224. The beam uses unit initial area. -/
def E224 (B : Beam) : Prop :=
  B.area 0 = 1

/-- E225. The initial null expansion vanishes. -/
def E225 (B : Beam) : Prop :=
  theta B 0 = 0

/-- E226. At a singular terminal cut the squared shear is continuous from within. -/
def E226 (B : Beam) (L : ℝ) : Prop :=
  B.area L = 0 → ContinuousWithinAt (shearCost B) (Icc 0 L) L

/-- E227. The measured null energy is nonnegative in the interior. -/
def E227 (B : Beam) (L : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x

/-- The initial conditions are tested for each orientation. -/
structure BeamScan (B : Beam) : Prop where
  unit : E224 B
  parallel : E225 B

/-- E228. The two orientations assign each cell the same initial entropy plus
production. -/
def E228 (j k : X → Current) (L : ℝ) : Prop :=
  ∀ y, initial (j y).u L + through (j y).withRates.production L =
  initial (k y).u L + through (k y).withRates.production L

/-- Compare the sum of initial entropy and integrated production
in each physical cell before reading either outgoing entropy. -/
structure OpposingScans (j k : X → Current) (B C : X → Beam) (L : ℝ) : Prop where
  outward : ClosedArray j B (fun _ => L)
  inward : ClosedArray k C (fun _ => L)
  profiles : ∀ y, BeamScan (B y) ∧ BeamScan (C y)
  nonneg : ∀ y, E227 (B y) L
  sameCell : E228 j k L

open NullStress IsolatedSlab Matrix

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile}

/-- E229. The measured stress tensor is continuous. -/
def E229 (T : Stress) : Prop :=
  Continuous T

/-- E230. Longitudinal energy flux and momentum density agree. -/
def E230 (T : Stress) : Prop :=
  ∀ z, T z 1 0 = T z 0 1

/-- E231. The energy current is differentiable in the longitudinal coordinate. -/
def E231 (T : Stress) : Prop :=
  ∀ t, Differentiable ℝ (fun x => current T (t,x))

/-- E232. The longitudinal pressure is differentiable in the longitudinal coordinate. -/
def E232 (T : Stress) : Prop :=
  ∀ t, Differentiable ℝ (fun x => pressure T (t,x))

/-- E233. The spatial derivative of the energy current is continuous. -/
def E233 (T : Stress) : Prop :=
  Continuous (spatial (current T))

/-- E234. The spatial derivative of the longitudinal pressure is continuous. -/
def E234 (T : Stress) : Prop :=
  Continuous (spatial (pressure T))

/-- E235. The side energy transfer is continuous. -/
def E235 (s : Profile) : Prop :=
  Continuous s

/-- E236. The side momentum transfer is continuous. -/
def E236 (u : Profile) : Prop :=
  Continuous u

/-- E237. The energy change equals the accumulated net energy transfer. -/
def E237 (T : Stress) (s : Profile) : Prop :=
  stripBalance (energy T) (current T) s

/-- E238. The momentum change equals the accumulated net momentum transfer. -/
def E238 (T : Stress) (u : Profile) : Prop :=
  stripBalance (current T) (pressure T) u

/-- Finite balances at fixed longitudinal coordinate. -/
structure StressScan (T : Stress) (s u : Profile) : Prop where
  cont : E229 T
  exchange : E230 T
  flux : E231 T
  force : E232 T
  currentSlope : E233 T
  pressureSlope : E234 T
  sideEnergy : E235 s
  sideMomentum : E236 u
  first : E237 T s
  second : E238 T u

/-- E239. No energy current exits through the slab end. -/
def E239 (T : X → Stress) (L : ℝ) : Prop :=
  ∀ y, ∀ t ∈ Icc 0 L, current (T y) (t,L) = 0

/-- E240. The pressure vanishes on the slab end. -/
def E240 (T : X → Stress) (L : ℝ) : Prop :=
  ∀ y, ∀ t ∈ Icc 0 L, pressure (T y) (t,L) = 0

/-- E241. The integrated difference of the two side transfers sums to zero. -/
def E241 (s u : X → Profile) (L : ℝ) : Prop :=
  ∑ y, through (s y - u y) L = 0

/-- E242. The forward scan samples the stress on the outgoing diagonal. -/
def E242 (T : X → Stress) (B : X → Beam) (L : ℝ) : Prop :=
  ∀ y, ∀ x ∈ Icc 0 L, (B y).T x = T y (x,x)

/-- E243. The reverse scan samples the same stress in reverse order. -/
def E243 (T : X → Stress) (C : X → Beam) (L : ℝ) : Prop :=
  ∀ y, ∀ x ∈ Icc 0 L, (C y).T (L-x) = T y (x,x)

/-- E244. The chosen inertial frame minimizes measured total energy. -/
def E244 (T : X → Stress) (L : ℝ) : Prop :=
  ∀ A : Wigner.timeKeeping,
  measuredMomentum T L 0 ≤ (Wigner.toMatrix A *ᵥ measuredMomentum T L) 0

/-- The second beam visits the same stationary cells in the reverse
order. Stress is expressed in the common coordinates of the body.
The width is taken in an energy-minimizing inertial frame. -/
structure SlabExperiment (T : X → Stress) (s u : X → Profile)
    (B C : X → Beam) (L : ℝ) : Prop where
  cell : ∀ y, StressScan (T y) (s y) (u y)
  currentEnd : E239 T L
  pressureEnd : E240 T L
  internal : E241 s u L
  forward : E242 T B L
  backward : E243 T C L
  minimum : E244 T L
end

/-! ## Boundary spectra and replica data -/

section
open Filter Topology Real ModularSpectrum

open BoundaryReadings

/-- E245. Left plane weights are nonnegative. -/
def E245 {ι : Type*} (T : Data ι) : Prop :=
  ∀ i, 0 ≤ T.h i

/-- E246. Right plane weights are nonnegative. -/
def E246 {ι : Type*} (T : Data ι) : Prop :=
  ∀ i, 0 ≤ T.hbar i

/-- E247. The total scaling dimension of the plane vacuum vanishes. -/
def E247 {ι : Type*} (T : Data ι) : Prop :=
  T.h T.vac + T.hbar T.vac = 0

/-- E248. Left cylinder energies match the exponential coordinate response. -/
def E248 {ι : Type*} (c : ℝ) (T : Data ι) : Prop :=
  ∀ i, T.left i = stress c (T.h i) Real.exp 0

/-- E249. Right cylinder energies match the exponential coordinate response. -/
def E249 {ι : Type*} (c : ℝ) (T : Data ι) : Prop :=
  ∀ i, T.right i = stress c (T.hbar i) Real.exp 0

/-- E250. One regulator cell obeys the quarter-turn cycle identity. -/
def E250 {ι : Type*} (T : Data ι) : Prop :=
  ∀ n, localRule (T.W n)

/-- E251. Finite lattices and finite spectral sums agree as their cutoffs grow
independently. -/
def E251 {ι : Type*} (T : Data ι) : Prop :=
  ∀ b d : ℂ, 0 < b.re → 0 < d.re → regularization T b d

/-- Plane vacuum, local anomalous stress response, convergence of
thermal traces and rotation of a single cell in the regulator. -/
structure CylinderExperiment {ι : Type*} (c : ℝ) (T : Data ι) : Prop where
  leftWeight : E245 T
  rightWeight : E246 T
  vacuum : E247 T
  leftResponse : E248 c T
  rightResponse : E249 c T
  cell : E250 T
  regulate : E251 T
end

section
open Filter Topology Real Set Shannon

/-- E252. The normalized boundary action agrees locally with bulk plus angular work. -/
def E252 {N : ℕ} (u : Fin (N+1) → ℝ) (G ℏ : ℝ) (bulk curve : ℝ → ℝ) : Prop :=
  ReplicaReadings.action (EntropyReadings.probabilities u) =ᶠ[𝓝 1]
    fun n => bulk n + ReplicaReadings.angle n * curve n / (8*π*G*ℏ)

/-- E253. The first-order odd part of the bulk response vanishes. -/
def E253 (bulk : ℝ → ℝ) : Prop :=
  Tendsto (fun t => t⁻¹ * (bulk (1+t) - bulk (1-t))) (𝓝[≠] 0) (𝓝 0)

/-- E254. The measured seam length is continuous at replica number one. -/
def E254 (curve : ℝ → ℝ) : Prop :=
  ContinuousAt curve 1

/-- E255. The reference length is among the admissible lengths. -/
def E255 (curve : ℝ → ℝ) (lengths : Set ℝ) : Prop :=
  curve 1 ∈ lengths

/-- E256. No admissible length beats the reference at arbitrarily fine resolution. -/
def E256 (curve : ℝ → ℝ) (lengths : Set ℝ) : Prop :=
  ∀ s ∈ lengths, ∀ ε : ℝ, 0 < ε → curve 1 ≤ s + ε

/-- Logarithmic scores refer only to the nonempty support. The bulk and
boundary calculations are compared locally near replica number one. -/
structure ReplicaExperiment {N : ℕ} (u : Fin (N+1) → ℝ) (G ℏ : ℝ)
    (bulk curve : ℝ → ℝ) (lengths : Set ℝ) : Prop where
  seam : E252 u G ℏ bulk curve
  reversal : E253 bulk
  continuous : E254 curve
  member : E255 curve lengths
  compare : E256 curve lengths
end

end
end Theory.ExperimentalConditions
