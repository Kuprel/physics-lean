import math.BathReadings
import math.FlightReadings
import math.HorizonResponse
import physics.HorizonAxioms
import physics.Scales
import physics.Axioms

/-! # Transport and reaction rates

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open MeasureTheory Filter Topology Real Set Axioms BoltzmannCollision BoltzmannCurrent

open FlightReadings

variable {P : Type*} [MeasurableSpace P]

/-- A172. The cell entropy reading is measurable near the observation. -/
def Axioms.A172 (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun q => w q * entropy (F r q)) μ

/-- A173. Cell populations are locally positive. -/
def Axioms.A173 (μ : Measure P) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  nearby μ t (fun q r => 0 < F r q)

/-- A174. Cell populations are locally differentiable. -/
def Axioms.A174 (μ : Measure P) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  nearby μ t (fun q r => DifferentiableAt ℝ (fun x => F x q) r)

/-- A175. One integrable envelope bounds the weighted cell readings. -/
def Axioms.A175 (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop :=
  ∃ b : P → ℝ, Integrable b μ ∧ nearby μ t (fun q r =>
    |w q| * (1 + |log (F r q)|) * (F r q + |deriv (fun x => F x q) r|) ≤ b q)

structure Axioms.CellReadings (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop where
  value : Axioms.A172 μ w F t
  positive : Axioms.A173 μ F t
  smooth : Axioms.A174 μ F t
  envelope : Axioms.A175 μ w F t

theorem Axioms.CellReadings.budget {μ : Measure P} {w : P → ℝ} {F : ℝ → P → ℝ} {t : ℝ}
    (lab : CellReadings μ w F t) : Budget μ w F t :=
  Budget.of_local lab.value lab.positive lab.smooth lab.envelope

/-- A176. All colliding populations are positive at the observation. -/
def Axioms.A176 (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ q, 0 < f x q

/-- A177. Total momentum agrees before and after a collision. -/
def Axioms.A177 (ν : Measure (Channel P)) (p : P → Four) : Prop :=
  ∀ᵐ a ∂ν, p a.1.1 + p a.1.2 = p a.2.1 + p a.2.2

/-- A178. The net logarithmic event count is integrable. -/
def Axioms.A178 (ν : Measure (Channel P)) (f : Four → P → ℝ) (x : Four) : Prop :=
  let φ := fun q => -log (f x q)
  Integrable (fun a => event (f x) φ a + event (f x) φ a.swap) ν

/-- A179. Weighted flight readings are measurable at each resolution. -/
def Axioms.A179 (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    ∀ n, AEStronglyMeasurable (fun q => φ q * flight p f x n q) μ

/-- A180. One integrable envelope bounds all resolutions of the flight test. -/
def Axioms.A180 (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    ∃ b : P → ℝ, Integrable b μ ∧ ∀ n, ∀ᵐ q ∂μ, ‖φ q * flight p f x n q‖ ≤ b q

/-- A181. Flight and collision counters agree in the fine-resolution limit. -/
def Axioms.A181 (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    Tendsto (fun n => (∫ q, φ q * flight p f x n q ∂μ) -
      ∫ a, event (f x) φ a + event (f x) φ a.swap ∂ν) atTop (𝓝 0)

structure Axioms.FlightExperiment (μ : Measure P) (ν : Measure (Channel P))
    (p : P → Four) (f : Four → P → ℝ) (x : Four) : Prop where
  positive : Axioms.A176 f x
  elastic : Axioms.A177 ν p
  cells : ∀ i, Axioms.CellReadings μ (fun q => p q i) (line f x i) 0
  logCounts : Axioms.A178 ν f x
  measurable : Axioms.A179 μ ν p f x
  bounded : Axioms.A180 μ ν p f x
  compare : Axioms.A181 μ ν p f x
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology Real Axioms PairFreezeOut

open BathReadings

/-- A182. The freeze-out scan starts at inverse temperature at least three. -/
def Axioms.A182 (s : ℝ) : Prop :=
  3 ≤ s

/-- A183. The bath occupation scale is positive. -/
def Axioms.A183 (b : ℝ) : Prop :=
  0 < b

/-- A184. The reaction rate is positive. -/
def Axioms.A184 (r : ℝ) : Prop :=
  0 < r

/-- A185. The expansion scale is positive. -/
def Axioms.A185 (h : ℝ) : Prop :=
  0 < h

/-- A186. The expansion rate is inversely proportional to squared inverse
temperature. -/
def Axioms.A186 (H : ℝ → ℝ) (s h : ℝ) : Prop :=
  ∀ x ≥ s, H x * x^2 = h

/-- A187. Initial abundance is nonnegative. -/
def Axioms.A187 (Y : ℝ → ℝ) (s : ℝ) : Prop :=
  0 ≤ Y s

/-- A188. Forward and reverse counts agree at loading. -/
def Axioms.A188 (Y : ℝ → ℝ) (s b r : ℝ) : Prop :=
  forward Y r s = backward r b s

/-- A189. The short-flight discrepancy tends to zero. -/
def Axioms.A189 (Y H : ℝ → ℝ) (s b r : ℝ) : Prop :=
  ∀ x ≥ s, Tendsto (error Y H r b x) (𝓝[≠] 0) (𝓝 0)

structure Axioms.BathExperiment (Y H : ℝ → ℝ) (s b r h : ℝ) : Prop where
  start : Axioms.A182 s
  occupation : Axioms.A183 b
  reaction : Axioms.A184 r
  clock : Axioms.A185 h
  expansion : Axioms.A186 H s h
  initial : Axioms.A187 Y s
  loading : Axioms.A188 Y s b r
  flights : Axioms.A189 Y H s b r
end
end Theory
end

section
namespace Theory
noncomputable section
open Set MeasureTheory Filter Topology Real Axioms FlightReadings
  LightSheets Raychaudhuri MetricLightSheets RayTransport Rays EinsteinSheet
  GasLightSheet GasFlux
open Curvature (SmoothFn smoothD)
open scoped Matrix.Norms.Operator NNReal
open Scales

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
  {p : P → BoltzmannCollision.Four} {F : ℝ → P → ℝ}
  {a : Arc} {e : Extension a} {G ℏ c m : ℝ}

/-- A190. The measured logarithmic cut bounds the initial populations from below. -/
def Axioms.A190 (μ : Measure P) (F : ℝ → P → ℝ) (b : ℝ≥0) : Prop :=
  ∀ᵐ q ∂μ, exp (-(b : ℝ)) ≤ F 0 q

/-- A191. The initial weighted count fits the contraction budget. -/
def Axioms.A191 (μ : Measure P) (p : P → BoltzmannCollision.Four)
    (F : ℝ → P → ℝ) (e : Extension a) (c : ℝ) (b : ℝ≥0) : Prop :=
  (1+(b : ℝ)) * (∫ q, weight p q * F 0 q ∂μ) ≤
    -expansion (metricOptics e).J (metricOptics e).V c / (4 * (newtonLength * actionLength))

/- Apply the heat and area observations to first-order expansion and
zeroth-order gas flux on each null tangent pencil. This specifies the
experimental domain and the quarter-area coefficient explicitly. -/
/-- A192. The cut is strictly inside the measured ray segment. -/
def Axioms.A192 (e : Extension a) (c : ℝ) : Prop :=
  c ∈ Ioo 0 e.stop

/-- A193. Gas momenta lie on the measured mass shell. -/
def Axioms.A193 (p : P → BoltzmannCollision.Four) (m : ℝ) : Prop :=
  GasFlux.shell p m

/-- A194. Second moments of the gas are finite in the interior. -/
def Axioms.A194 (μ : Measure P) (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ)
    (e : Extension a) (c : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 (e.stop-c), ∀ i j, Integrable
  (fun q => lower (p q) i * lower (p q) j * F t q) μ

/-- A195. Short occupation increments satisfy the flux bound. -/
def Axioms.A195 (μ : Measure P) (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ)
    (e : Extension a) (c : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 (e.stop-c), ∀ᵐ q ∂μ, GasReadings.increments p F actionLength t q

/-- A196. The initial particle count is measurable. -/
def Axioms.A196 (μ : Measure P) (p : P → BoltzmannCollision.Four) (F : ℝ → P → ℝ) : Prop :=
  AEStronglyMeasurable (fun q => weight p q * F 0 q) μ

structure Axioms.GasExperiment (μ : Measure P) (p : P → BoltzmannCollision.Four)
    (F : ℝ → P → ℝ) (e : Extension a) (c m : ℝ) : Prop where
  inside : Axioms.A192 e c
  shell : Axioms.A193 p m
  source : ∀ t ∈ Icc 0 (e.stop-c), ∀ k, Horizon.IsLightRay k →
      Axioms.HeatComparison actionLength (1 / (4 * actionLength * newtonLength)) 1
        (fun s => -Horizon.quad (contraction (GasReadings.R e c t)) k * s)
        (fun _ => Horizon.quad (GasFlux.stress μ p (F t)) k)
  cells : ∀ t ∈ Icc 0 (e.stop-c), Axioms.CellReadings μ (weight p) F t
  moments : Axioms.A194 μ p F e c
  changes : Axioms.A195 μ p F e c
  count : Axioms.A196 μ p F
  initial : ∃ b, Axioms.A190 μ F b ∧ Axioms.A191 μ p F e c b
end
end Theory
end
