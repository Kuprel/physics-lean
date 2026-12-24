import math.PlaneMass
import math.EuclideanGap
import math.Stone

/-!
# Local scalar field axioms on the Minkowski plane

We use real Schwartz tests for a Hermitian field. Its values act by
complex-linear endomorphisms on a common complex dense domain. Both
the translation spectral measures and the generators refer to the
given unitary representation U(a) = exp(−i(a⁰H − a¹P)) with H ≥ 0. Since φ(x+a) = U(a) φ(x) U(a)⁻¹, the time-reflected
field φ(−t,x) has the usual Wightman form. Products below are genuine operator products on that domain.
-/
namespace Theory.ScalarAxioms
open BulkDistribution (Test Plane)
open PlanePoincare (translate clock)
open PlaneSeparation (Separated)
open MeasureTheory TopologicalSpace Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} (o : D) (φ : Test →ₗ[ℝ] Module.End ℂ D)
    (U : PlanePoincare →* (E ≃ₗᵢ[ℂ] E))

def create (l : List Test) : D := l.foldr (fun f v => φ f v) o
def moment (l : List Test) : ℂ := ⟪o.val,(create o φ l).val⟫_ℂ

def cumulant (F : Fin 4 → Test) : ℂ :=
  moment o φ [F 0,F 1,F 2,F 3] -
    moment o φ [F 0,F 1] * moment o φ [F 2,F 3] -
    moment o φ [F 0,F 2] * moment o φ [F 1,F 3] -
    moment o φ [F 0,F 3] * moment o φ [F 1,F 2]

def Interacting : Prop :=
  ∃ F : Fin 4 → Test, (∀ i, HasCompactSupport ⇑(F i)) ∧ cumulant o φ F ≠ 0

def SpectrumCondition : Prop :=
  ∀ x : E, ∃ μ : Measure Plane, IsFiniteMeasure μ ∧ μ.real Set.univ = ‖x‖^2 ∧
    μ.support ⊆ PlaneMass.shell ∧
    ∀ u : Plane, (∫ p, Complex.exp (-((u.1*p.1-u.2*p.2:ℝ):ℂ)*Complex.I) ∂μ) =
      ⟪x,U (translate u) x⟫_ℂ

def Massive : Prop :=
  ∀ a, ∃ V : Stone.Flow E, (∀ s, V.U s = U (clock a s)) ∧
    IsSelfAdjoint (Stone.generator V) ∧
    (o.val,0) ∈ (Stone.generator V).graph ∧
    (∀ x, (x,0) ∈ (Stone.generator V).graph → ∃ c : ℂ, x = c • o.val) ∧
    (∀ x y, (x,y) ∈ (Stone.generator V).graph →
      1/16 * ‖x - ⟪o.val,x⟫_ℂ • o.val‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
    0 ∈ EuclideanGap.spectrum (Stone.generator V) ∧
    ∀ z ∈ EuclideanGap.spectrum (Stone.generator V),
      z = 0 ∨ ∃ r : ℝ, 1/16 ≤ r ∧ z = (r:ℂ)

/-- Spatial clustering at every fixed time difference, for arbitrary states. -/
def Clustering : Prop :=
  ∀ (x y : E) (u : ℝ),
    Tendsto (fun r => ⟪x,U (translate (u,r)) y⟫_ℂ)
      atTop (𝓝 (⟪x,o.val⟫_ℂ * ⟪o.val,y⟫_ℂ)) ∧
    Tendsto (fun r => ⟪x,U (translate (u,r)) y⟫_ℂ)
      atBot (𝓝 (⟪x,o.val⟫_ℂ * ⟪o.val,y⟫_ℂ))

structure Field : Prop where
  separable : SeparableSpace E
  dense : Dense (D : Set E)
  unit : ‖o.val‖ = 1
  strong : ∀ x : E, Continuous (fun g => U g x)
  vacuum : ∀ g, U g o.val = o.val
  unique : ∀ x, (∀ u, U (translate u) x = x) → ∃ c : ℂ, x = c • o.val
  spectrum : SpectrumCondition U
  massive : Massive o U
  distribution : ∀ x : D, Continuous (fun f => (φ f x).val)
  tempered : ∀ k, Continuous (fun F : Fin k → Test => moment o φ (List.ofFn F))
  symmetric : ∀ f (x y : D), ⟪(φ f x).val,y.val⟫_ℂ = ⟪x.val,(φ f y).val⟫_ℂ
  covariance : ∀ g (x : D), ∃ y : D, U g x.val = y.val ∧
    ∀ f, U g (φ f x).val = (φ (g • f) y).val
  local_commutation : ∀ f g, Separated f g → Commute (φ f) (φ g)
  cyclic : Dense (↑(Submodule.span ℂ (Set.range (fun l => (create o φ l).val))) : Set E)
  centered : ∀ f, moment o φ [f] = 0
  excited : ∃ f, (φ f o).val ≠ 0 ∧ ⟪o.val,(φ f o).val⟫_ℂ = 0
  interacting : Interacting o φ

/-- The same field, regarded as a possibly unbounded operator on the Hilbert space. -/
def operator (f : Test) : E →ₗ.[ℂ] E where
  domain := D
  toFun := D.subtype.comp (φ f)

variable {o φ U}

theorem Field.adjoint (h : Field o φ U) (f : Test) :
    operator φ f ≤ (operator φ f).adjoint := by
  have e : (operator φ f).IsFormalAdjoint (operator φ f) := h.symmetric f
  exact e.le_adjoint h.dense

theorem Field.closable (h : Field o φ U) (f : Test) : (operator φ f).IsClosable :=
  (LinearPMap.adjoint_isClosed (T := operator φ f) h.dense).isClosable.leIsClosable
    (h.adjoint f)

end
end Theory.ScalarAxioms
