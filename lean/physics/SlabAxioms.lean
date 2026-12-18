import math.SealedReadings
import math.SlabSignals
import physics.EntropyAxioms
import physics.Axioms

/-! # Paired light sheets and slab stresses

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Set Filter Topology MeasureTheory Spacelike LightSheets NullSlabFlux
  Axioms EntropyReadings

open SealedReadings SlabReadings
variable {X : Type} [Fintype X]

/-- A240. The current scan has positive length. -/
def Axioms.A240 (L : ℝ) : Prop :=
  0 < L

/-- A241. The area-weighted entropy density is continuous. -/
def Axioms.A241 (j : Current) : Prop :=
  Continuous j.u

/-- A242. The area-weighted longitudinal entropy current is continuous. -/
def Axioms.A242 (j : Current) : Prop :=
  Continuous j.v

/-- A243. The time derivative of the weighted density is continuous. -/
def Axioms.A243 (j : Current) : Prop :=
  Continuous (temporal j.u)

/-- A244. The spatial derivative of the weighted current is continuous. -/
def Axioms.A244 (j : Current) : Prop :=
  Continuous (spatial j.v)

/-- A245. The transverse entropy divergence is continuous. -/
def Axioms.A245 (j : Current) : Prop :=
  Continuous j.side

/-- A246. The weighted density is differentiable in time. -/
def Axioms.A246 (j : Current) : Prop :=
  ∀ x, Differentiable ℝ (fun t => j.u (t,x))

/-- A247. The weighted current is differentiable along the beam. -/
def Axioms.A247 (j : Current) : Prop :=
  ∀ t, Differentiable ℝ (fun x => j.v (t,x))

/-- A248. Longitudinal entropy flows forward in the sampled triangle. -/
def Axioms.A248 (j : Current) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, 0 ≤ j.v (t,x)

/-- A249. The weighted current is at most the weighted density. -/
def Axioms.A249 (j : Current) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, j.v (t,x) ≤ j.u (t,x)

/-- A250. The cut and the transported beam have equal area. -/
def Axioms.A250 (j : Current) (B : Beam) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, j.area (x,x) = B.area x

/-- A251. The normal component agrees with the entropy flux on the cut. -/
def Axioms.A251 (j : Current) (B : Beam) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, j.density (x,x) - j.flow (x,x) = B.s x

/-- A252. There is no longitudinal entropy flux through the terminal face. -/
def Axioms.A252 (j : Current) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, j.v (t,L) = 0

/-- Current profiles and finite relative entropy readings on one ray. -/
structure Axioms.CurrentScan (j : Current) (B : Beam) (L : ℝ) : Prop where
  length : Axioms.A240 L
  density : Axioms.A241 j
  flow : Axioms.A242 j
  densityRate : Axioms.A243 j
  flowRate : Axioms.A244 j
  side : Axioms.A245 j
  time : Axioms.A246 j
  space : Axioms.A247 j
  forward : Axioms.A248 j L
  speed : Axioms.A249 j L
  probe : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, A232 (j.withRates.production (t,x))
  area : Axioms.A250 j B L
  normal : Axioms.A251 j B L
  sealedEnd : Axioms.A252 j L

/-- A253. The integrated transverse entropy flux sums to zero. -/
def Axioms.A253 (j : X → Current) (L : X → ℝ) : Prop :=
  ∑ y, through (j y).side (L y) = 0

/-- Each ordered transfer is counted once at departure and once with
the opposite sign at arrival. A single side need not have zero flux. -/
structure Axioms.ClosedArray (j : X → Current) (B : X → Beam) (L : X → ℝ) : Prop where
  rays : ∀ y, CurrentScan (j y) (B y) (L y)
  balance : Axioms.A253 j L
end
end Theory
end

section
namespace Theory
noncomputable section
open Real Set MeasureTheory Axioms Spacelike LightSheets NullSlabFlux
  Bekenstein BekensteinMass EntropyReadings

open SlabReadings

variable {X : Type} [Fintype X] {j k : X → Current} {B C : X → Beam} {L : ℝ}

/-- A254. The beam uses unit initial area. -/
def Axioms.A254 (B : Beam) : Prop :=
  B.area 0 = 1

/-- A255. The initial null expansion vanishes. -/
def Axioms.A255 (B : Beam) : Prop :=
  theta B 0 = 0

/-- A256. The measured null energy varies continuously on the segment. -/
def Axioms.A256 (B : Beam) (L : ℝ) : Prop :=
  ContinuousOn B.energy (Icc 0 L)

/-- A257. The squared shear varies continuously up to the terminal cut. -/
def Axioms.A257 (B : Beam) (L : ℝ) : Prop :=
  ContinuousOn (shearCost B) (Icc 0 L)

/-- A258. The measured null energy is nonnegative in the interior. -/
def Axioms.A258 (B : Beam) (L : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x

/-- The same procedure is applied in each orientation. -/
structure Axioms.BeamScan (B : Beam) (L : ℝ) : Prop where
  unit : Axioms.A254 B
  parallel : Axioms.A255 B
  energy : Axioms.A256 B L
  shear : Axioms.A257 B L
  nonneg : Axioms.A258 B L

theorem Axioms.BeamScan.test {B : Beam} {L : ℝ} (scan : BeamScan B L) :
    ProfileTest B L :=
  ⟨scan.unit,scan.parallel,scan.energy,scan.shear,scan.nonneg⟩

/-- A259. The two orientations assign each cell the same initial entropy plus
production. -/
def Axioms.A259 (j k : X → Current) (L : ℝ) : Prop :=
  ∀ y, initial (j y).u L + through (j y).withRates.production L =
  initial (k y).u L + through (k y).withRates.production L

/-- Compare the sum of initial entropy and integrated production
in each physical cell before reading either outgoing entropy. -/
structure Axioms.OpposingScans (j k : X → Current) (B C : X → Beam) (L : ℝ) : Prop where
  outward : ClosedArray j B (fun _ => L)
  inward : ClosedArray k C (fun _ => L)
  profiles : ∀ y, BeamScan (B y) L ∧ BeamScan (C y) L
  sameCell : Axioms.A259 j k L

open NullStress IsolatedSlab Matrix

variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {T : X → Stress} {s u : X → Profile}

/-- A260. The measured stress tensor is continuous. -/
def Axioms.A260 (T : Stress) : Prop :=
  Continuous T

/-- A261. Longitudinal energy flux and momentum density agree. -/
def Axioms.A261 (T : Stress) : Prop :=
  ∀ z, T z 1 0 = T z 0 1

/-- A262. The energy current is differentiable in the longitudinal coordinate. -/
def Axioms.A262 (T : Stress) : Prop :=
  ∀ t, Differentiable ℝ (fun x => current T (t,x))

/-- A263. The longitudinal pressure is differentiable in the longitudinal coordinate. -/
def Axioms.A263 (T : Stress) : Prop :=
  ∀ t, Differentiable ℝ (fun x => pressure T (t,x))

/-- A264. The spatial derivative of the energy current is continuous. -/
def Axioms.A264 (T : Stress) : Prop :=
  Continuous (spatial (current T))

/-- A265. The spatial derivative of the longitudinal pressure is continuous. -/
def Axioms.A265 (T : Stress) : Prop :=
  Continuous (spatial (pressure T))

/-- A266. The side energy transfer is continuous. -/
def Axioms.A266 (s : Profile) : Prop :=
  Continuous s

/-- A267. The side momentum transfer is continuous. -/
def Axioms.A267 (u : Profile) : Prop :=
  Continuous u

/-- A268. The energy change equals the accumulated net energy transfer. -/
def Axioms.A268 (T : Stress) (s : Profile) : Prop :=
  stripBalance (energy T) (current T) s

/-- A269. The momentum change equals the accumulated net momentum transfer. -/
def Axioms.A269 (T : Stress) (u : Profile) : Prop :=
  stripBalance (current T) (pressure T) u

/-- Finite balances at fixed longitudinal coordinate. -/
structure Axioms.StressScan (T : Stress) (s u : Profile) : Prop where
  cont : Axioms.A260 T
  exchange : Axioms.A261 T
  flux : Axioms.A262 T
  force : Axioms.A263 T
  currentSlope : Axioms.A264 T
  pressureSlope : Axioms.A265 T
  sideEnergy : Axioms.A266 s
  sideMomentum : Axioms.A267 u
  first : Axioms.A268 T s
  second : Axioms.A269 T u

theorem Axioms.StressScan.integrated {T : Stress} {s u : Profile} (scan : StressScan T s u) :
    Integrated T s u :=
  ⟨scan.cont,scan.exchange,scan.flux,scan.force,scan.currentSlope,
    scan.pressureSlope,scan.sideEnergy,scan.sideMomentum,scan.first,scan.second⟩

/-- A270. No energy current exits through the slab end. -/
def Axioms.A270 (T : X → Stress) (L : ℝ) : Prop :=
  ∀ y, ∀ t ∈ Icc 0 L, current (T y) (t,L) = 0

/-- A271. The pressure vanishes on the slab end. -/
def Axioms.A271 (T : X → Stress) (L : ℝ) : Prop :=
  ∀ y, ∀ t ∈ Icc 0 L, pressure (T y) (t,L) = 0

/-- A272. The integrated difference of the two side transfers sums to zero. -/
def Axioms.A272 (s u : X → Profile) (L : ℝ) : Prop :=
  ∑ y, through (s y - u y) L = 0

/-- A273. The forward scan samples the stress on the outgoing diagonal. -/
def Axioms.A273 (T : X → Stress) (B : X → Beam) (L : ℝ) : Prop :=
  ∀ y, ∀ x ∈ Icc 0 L, (B y).T x = T y (x,x)

/-- A274. The reverse scan samples the same stress in reverse order. -/
def Axioms.A274 (T : X → Stress) (C : X → Beam) (L : ℝ) : Prop :=
  ∀ y, ∀ x ∈ Icc 0 L, (C y).T (L-x) = T y (x,x)

/-- A275. The chosen inertial frame minimizes measured total energy. -/
def Axioms.A275 (T : X → Stress) (L : ℝ) : Prop :=
  ∀ A : Wigner.timeKeeping,
  measuredMomentum T L 0 ≤ (Wigner.toMatrix A *ᵥ measuredMomentum T L) 0

/-- The second beam visits the same stationary cells in the reverse
order. Stress is expressed in the common coordinates of the body.
The width is taken in an energy-minimizing inertial frame. -/
structure Axioms.SlabExperiment (T : X → Stress) (s u : X → Profile)
    (B C : X → Beam) (L : ℝ) : Prop where
  cell : ∀ y, StressScan (T y) (s y) (u y)
  currentEnd : Axioms.A270 T L
  pressureEnd : Axioms.A271 T L
  internal : Axioms.A272 s u L
  forward : Axioms.A273 T B L
  backward : Axioms.A274 T C L
  minimum : Axioms.A275 T L
end
end Theory
end
