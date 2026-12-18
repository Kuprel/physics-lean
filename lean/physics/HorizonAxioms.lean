import math.ThermalClock
import math.PacketSpectrum
import math.SurfaceReadings
import physics.Axioms

/-! # Horizon geometry and heat

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open MeasureTheory Set Axioms NoetherPotential CovariantDensity
  PalatiniDensity BifurcationCharge

variable {A X : Type*} [CommRing A] [Algebra ℝ A] [MeasurableSpace X]

/-- A197. The two measured metric matrices are inverses. -/
def Axioms.A197 (p : Patch A) : Prop :=
  p.g * p.gi = 1

/-- A198. The surface metric is symmetric. -/
def Axioms.A198 (p : Patch A) : Prop :=
  p.g.transpose = p.g

/-- A199. The measured volume density at the centre is one. -/
def Axioms.A199 (p : Patch A) : Prop :=
  p.ev p.v = 1

/-- A200. The inverse metric at the centre agrees with the calibrated frame. -/
def Axioms.A200 (p : Patch A) : Prop :=
  ∀ i j, p.ev (p.gi i j) = Horizon.eta i j

/-- A201. The generator vanishes at the centre. -/
def Axioms.A201 (p : Patch A) : Prop :=
  ∀ i, p.ev (p.ξ i) = 0

/-- A202. The first derivative of the generator is the measured normal boost. -/
def Axioms.A202 (p : Patch A) (rate : ℝ) : Prop :=
  ∀ i j, p.ev (p.D.d j (p.ξ i)) =
  StationaryGeometry.boost rate (Pi.single j 1) i

/-- A203. Metric variations agree with their boundary work. -/
def Axioms.A203 (p : Patch A) (G c Λ : ℝ) : Prop :=
  SurfaceReadings.balanced p.D id (theory p G c Λ 0).tensor

/-- A204. Connection variations agree with their boundary work. -/
def Axioms.A204 (p : Patch A) (G c Λ : ℝ) : Prop :=
  SurfaceReadings.balanced p.D id (theory p G c Λ 0).conn

/-- A205. A coordinate change varies the density by its divergence. -/
def Axioms.A205 (p : Patch A) (G c Λ : ℝ) : Prop :=
  let T := theory p G c Λ 0
  ∀ ξ, T.tensor.vary p.D (T.tensorLie ξ) + T.conn.vary p.D (CovariantDensity.lie p.D T.Γ ξ) =
    NoetherPotential.div p.D (fun i => T.L * ξ i)

structure Axioms.SurfaceSite (p : Patch A) (G c Λ rate : ℝ) : Prop where
  inverse : Axioms.A197 p
  symmetric : Axioms.A198 p
  volume : Axioms.A199 p
  rods : Axioms.A200 p
  centre : Axioms.A201 p
  change : Axioms.A202 p rate
  tensor : Axioms.A203 p G c Λ
  connection : Axioms.A204 p G c Λ
  chart : Axioms.A205 p G c Λ

/-- A206. At least one oriented normal boost has positive rate. -/
def Axioms.A206 (rate : X → ℝ) : Prop :=
  ∃ x, 0 < rate x

/-- A207. Measured boost rates are parallel along connecting paths. -/
def Axioms.A207 (rate : X → ℝ) : Prop :=
  ∀ x y, ∃ p : ℝ → X, p 0 = x ∧ p 1 = y ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => rate (p u)) 0 t

structure Axioms.SurfaceExperiment (μ : Measure X) (F : X → Patch A)
    (G c Λ : ℝ) (rate : X → ℝ) : Prop where
  localTest : ∀ᵐ x ∂μ, Axioms.SurfaceSite (F x) G c Λ (rate x)
  positive : Axioms.A206 rate
  transport : Axioms.A207 rate
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology Real Set RadiationFluid Axioms Raychaudhuri

open HeatReadings

/-- A208. The radiation pressure coefficient is positive. -/
def Axioms.A208 (P : Profile) : Prop :=
  0 < P.a

/-- A209. The fluid velocity is a unit timelike vector. -/
def Axioms.A209 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1

/-- A210. The initial velocity is future directed. -/
def Axioms.A210 (P : Profile) : Prop :=
  P.u 0 0 < 0

/-- A211. The temperature profile is differentiable. -/
def Axioms.A211 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t

/-- A212. The velocity profile is differentiable. -/
def Axioms.A212 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t

/-- A213. Relative temperature changes follow the integrated thermal clock. -/
def Axioms.A213 (P : Profile) (ℏ L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, follows P.temp (HeatReadings.clock P ℏ) t

/-- A214. Relative frequency changes follow the integrated thermal clock. -/
def Axioms.A214 (P : Profile) (ℏ L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, follows P.omega (HeatReadings.clock P ℏ) t

structure Axioms.ThermalProfile (P : Profile) (ℏ L : ℝ) : Prop where
  coefficient : Axioms.A208 P
  unit : Axioms.A209 P L
  start : Axioms.A210 P
  temperature : Axioms.A211 P L
  velocity : Axioms.A212 P L
  tempBound : Axioms.A213 P ℏ L
  freqBound : Axioms.A214 P ℏ L

open scoped NNReal

/-- A215. The observation lasts longer than the thermal period at the lower edge. -/
def Axioms.A215 (ℏ L w : ℝ) : Prop :=
  ℏ < π * L * w

/-- A216. The thermal frequency stays above the measured lower edge. -/
def Axioms.A216 (P : Profile) (L w : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t

/-- A217. Brightness at a later time is at most twice its earlier value. -/
def Axioms.A217 (P : Profile) (L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, ∀ u ∈ Ioo 0 t, brightness P t ≤ 2 * brightness P u

structure Axioms.BrightnessWindow (P : Profile) (ℏ L : ℝ) : Prop where
  floor : ∃ w : ℝ≥0, Axioms.A215 ℏ L w ∧ Axioms.A216 P L w
  comparison : Axioms.A217 P L

/-- A218. Population ratios are given by the measured Boltzmann factor. -/
def Axioms.A218 (A : ℕ → RindlerReadings.Probe) (T : ℝ) : Prop :=
  ∀ n, ∃ j, ∀ i, (A n).p 0 j / (A n).p 0 i = exp (((A n).energy i - (A n).energy j)/T)

/-- A219. Probe information changes converge to the area response. -/
def Axioms.A219 (A : ℕ → RindlerReadings.Probe) (S : ℝ) : Prop :=
  Tendsto (fun n => deriv (A n).info 0) atTop (𝓝 S)

/-- A220. Probe energy changes converge to the measured heat. -/
def Axioms.A220 (A : ℕ → RindlerReadings.Probe) (Q : ℝ) : Prop :=
  Tendsto (fun n => deriv (A n).change 0) atTop (𝓝 Q)

/-- Compare area and heat on a common refinement of thermal probes. -/
def Axioms.HeatComparison (ℏ η κ : ℝ) (θ F : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ A : ℕ → RindlerReadings.Probe,
    Axioms.A218 A (ℏ * κ / (2 * π)) ∧
    Axioms.A219 A (η * areaChange θ ε) ∧ Axioms.A220 A (heat κ F ε)
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology Axioms GaussianReadings ModularStrip MeasureTheory KillingReadings
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {F R : Type*} [AddCommGroup F] [Module ℝ F]

/-- A221. Level correlations are the Gram matrix of packet amplitudes. -/
def Axioms.A221 (D : Lab F R) (n : ℕ) {μ : Measure Modes} (a : F → Packet μ) : Prop :=
  ∀ f g, D.level n f g = ⟪a f,a g⟫_ℂ

/-- A222. A time shift contributes the phase at the measured frequency. -/
def Axioms.A222 (D : Lab F R) {μ : Measure Modes} (a : F → Packet μ) : Prop :=
  ∀ t f, a (D.shift t f) = SpectralCharacters.rotate (t • KillingReadings.frequency) (a f)

/-- A223. Exterior frequencies are nonnegative. -/
def Axioms.A223 (μ : Measure HorizonModes.Mark) : Prop :=
  ∀ᵐ x ∂μ, 0 ≤ x.1

/-- A224. A half turn conjugates and attenuates the amplitude of each packet. -/
def Axioms.A224 (μ : Measure HorizonModes.Mark) : Prop :=
  ∀ᵐ x ∂μ, ∀ i : Bool, (if i then x.2.2.1 else x.2.2.2) =
    HorizonModes.turn x * conj (if i then x.2.1.1 else x.2.1.2)

/-- A225. The exterior amplitude budget is integrable. -/
def Axioms.A225 (μ : Measure HorizonModes.Mark) : Prop :=
  Integrable HorizonModes.budget μ

/-- A226. Finite exterior bands converge to the time signal. -/
def Axioms.A226 (μ : Measure HorizonModes.Mark) (f : ℝ → ℂ) : Prop :=
  ∀ t, Tendsto (fun n : ℕ => ∫ x in Metric.closedBall 0 (n:ℝ), HorizonModes.read x t ∂μ)
    atTop (𝓝 (f t))

/-- A227. Level readings are measurable under real scaling of a test. -/
def Axioms.A227 (D : KillingReadings.Lab F R) : Prop :=
  ∀ n f g, Measurable fun t : ℝ => D.level n (t • f) g

/-- A228. Equation pulses have zero self-correlation. -/
def Axioms.A228 (D : KillingReadings.Lab F R) : Prop :=
  ∀ n r, D.level n (D.equation r) (D.equation r) = 0

/-- A229. Correlations converge locally uniformly along clock orbits. -/
def Axioms.A229 (D : KillingReadings.Lab F R) : Prop :=
  ∀ f g, TendstoLocallyUniformly (fun n t => D.level n f (D.shift t g))
  (fun t => KillingReadings.entry D f (D.shift t g)) atTop

/-- The clock parameter is the negative of the normalized Killing time
divided by the inverse temperature in time units. -/
structure Axioms.KillingPackets (D : KillingReadings.Lab F R) : Prop where
  packets : ∀ n, ∃ (μ : Measure Modes) (a : F → Packet μ),
      Axioms.A221 D n a ∧ Axioms.A222 D a
  real : Axioms.A227 D
  free : Axioms.A228 D
  controlled : Axioms.A229 D
  half : ∀ f g : D.outside, ∃ μ, Axioms.A223 μ ∧ Axioms.A224 μ ∧
      Axioms.A225 μ ∧ Axioms.A226 μ (fun t => KillingReadings.entry D f (D.shift t g))
end
end Theory
end
