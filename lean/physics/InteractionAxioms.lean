import math.ActionReadings
import math.WeakOrientation
import physics.Axioms
import physics.QuadratureReadings

/-! # Interaction measurements

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Set ActionBasis ActionSeries Axioms SpinorContractions

open ActionReadings
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {q r : ℝ}

/-- A148. A spin-frame scan balances the two diagonal weights. -/
def Axioms.A148 (w : Word) : Prop :=
  ActionCovariance.balanced w

/-- A149. A lone two-form with scalar spectators has no detected component. -/
def Axioms.A149 (w : Word) : Prop :=
  ¬ loneStrength w

/-- A150. Charge rotations preserve the calibrated unit signal. -/
def Axioms.A150 (q r : ℝ) (w : Word) : Prop :=
  ∀ θ, same (ChiralMeasure.rotation (charge q r w) θ) 1

/-- Common comparisons for vertices and nonzero coefficients. -/
structure Axioms.VertexTests (q r : ℝ) (w : Word) : Prop where
  spin : Axioms.A148 w
  single : Axioms.A149 w
  phase : Axioms.A150 q r w

theorem Axioms.VertexTests.compared {w : Word} (h : VertexTests q r w)
    (attached : acts w) : Compared Eq q r w :=
  (compared_iff q r w).mpr ⟨attached,h.spin,h.single,fun θ => equal (h.phase θ)⟩

/-- A151. Derivatives of a detected coefficient act on fields. -/
def Axioms.A151 (P : Word → M) : Prop :=
  ∀ w, P w ≠ 0 → acts w

/-- A152. A blank coefficient has zero signal. -/
def Axioms.A152 (eval : Word → M → ℂ) : Prop :=
  ∀ w, same (eval w 0) 0

/-- A153. Reversing a Yukawa vertex conjugates its reading. -/
def Axioms.A153 (P : Word → M) (eval : Word → M → ℂ) : Prop :=
  ∀ w ∈ yukawa, same (eval (bar w) (P (bar w))) (star (eval w (P w)))

/-- In a local expansion the blank coefficient is read against zero.
Reversing a Yukawa channel keeps the first quadrature and reverses
the sign of the second. -/
structure Axioms.CoefficientReadings (P : Word → M) (eval : Word → M → ℂ)
    (q r : ℝ) : Prop where
  attached : Axioms.A151 P
  resolved : ∀ w, P w ≠ 0 → Axioms.VertexTests q r w
  blank : Axioms.A152 eval
  reverse : Axioms.A153 P eval

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A154. A driven vertex has at least one field. -/
def Axioms.A154 (vertex : ι → Word) : Prop :=
  ∀ i, Nonempty (Fin (fields (vertex i)))

/-- A155. Source readouts add under superposition. -/
def Axioms.A155 (out : ι → E → ℂ) : Prop :=
  ∀ i x y, same (out i (x+y)) (out i x + out i y)

/-- A156. The signal along each one-dimensional drive is measurable. -/
def Axioms.A156 (out : ι → E → ℂ) : Prop :=
  ∀ i x, Measurable fun t : ℝ => out i (t • x)

/-- Test the separate vertices before summing their contributions.
Compare the readout on a combined drive with the sum of the two
readings, and scan the intensity of each drive measurably. -/
structure Axioms.SourceReadings (vertex : ι → Word) (out : ι → E → ℂ)
    (q r : ℝ) : Prop where
  field : Axioms.A154 vertex
  resolved : ∀ i, Axioms.VertexTests q r (vertex i)
  add : Axioms.A155 out
  scan : Axioms.A156 out
end
end Theory
end

section
namespace Theory
noncomputable section
open Matrix Axioms YukawaSpectrum GaugeMasses Filter Topology
open scoped ComplexOrder

open WeakReadings

/-- A157. The weak vacuum doublet is nonzero. -/
def Axioms.A157 (vac : WeakDoublet.Vec) : Prop :=
  vac ≠ 0

/-- A158. The weak drive has a nonzero response. -/
def Axioms.A158 (weak : ℝ → ℝ) : Prop :=
  weak 1 ≠ 0

/-- A159. The weak drive has constant gain. -/
def Axioms.A159 (weak : ℝ → ℝ) : Prop :=
  ∀ r, weak r = weak 1 * r

/-- A160. The hypercharge drive has constant gain. -/
def Axioms.A160 (hyper : ℝ → ℝ) : Prop :=
  ∀ r, hyper r = hyper 1 * r

/-- A161. Distinct quark modes can be separated by a threshold. -/
def Axioms.A161 (F : Fin 3 → Vertex) : Prop :=
  ∀ k : Fin 3, k ≠ 2 → resolved (table (F k))

structure Axioms.WeakSector (vac : WeakDoublet.Vec) (weak hyper : ℝ → ℝ)
    (F : Fin 3 → Vertex) : Prop where
  vacuum : Axioms.A157 vac
  coupled : Axioms.A158 weak
  weakGain : Axioms.A159 weak
  hyperGain : Axioms.A160 hyper
  quarks : Axioms.A161 F

open NeutralDecay InvisibleMixing

/-- A162. The neutral parent has positive mass. -/
def Axioms.A162 (M : ℝ) : Prop :=
  0 < M

/-- A163. The mixing map preserves norm. -/
def Axioms.A163 {n : ℕ} (T : Vec n →ₗ[ℂ] Vec n) : Prop :=
  ∀ x, ‖T x‖ = ‖x‖

/-- A164. Each neutral channel rate is weighted by its squared amplitude. -/
def Axioms.A164 {n : ℕ} (s : Finset (Fin n)) (T : Vec n →ₗ[ℂ] Vec n) (M c : ℝ)
    (rate : ℝ → Fin n → Fin n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ i j,
    rate ε i j = Complex.normSq (((amplitudes T)ᴴ * project s * amplitudes T) i j) * events M c ε axial

/-- A common resolution and relativistic phase-space weights. Each
channel is read before the inclusive sum, with no condition on the
total rate. -/
structure Axioms.NeutralCounts {n : ℕ} (s : Finset (Fin n)) (T : Vec n →ₗ[ℂ] Vec n)
    (M c : ℝ) (rate : ℝ → Fin n → Fin n → ℝ) : Prop where
  positive : Axioms.A162 M
  preserve : Axioms.A163 T
  counts : Axioms.A164 s T M c rate
end
end Theory
end
