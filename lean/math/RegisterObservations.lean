import math.MeasuredRegisters
import math.ObservedTests
import math.CompleteReadouts

namespace Theory.MeasuredRegisters
noncomputable section
open scoped ComplexOrder
open Set StateCount ManyTables ManyBitPauli Laboratory Reconstruction CompleteReadouts
open ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone StateAutomorphisms

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) (b : Sites F) (n : ℕ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {C : WeightedChart (F 2) S} {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)}

local notation "E" => StateCount.System.Space (F (size n))
local notation "O" => observed D (size n)

abbrev inputs (L : Labs T) (n : ℕ) := preparationBasis (L.tests (size n)).weight

/-- The diagonal recording uses just the outcome probabilities. -/
def recording (Q : Complete O (size n)) : E →ₗ[ℝ] Register (n+1) :=
  (Matrix.diagonalLinearMap _ ℝ ℂ).comp
    (LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap.comp (Q.p (number n i)))

theorem outcome (Q : Complete O (size n)) (x) (i) :
    (recording D n Q x i i).re = Q.p (number n i) x := by
  change (Matrix.diagonal (fun j => (Q.p (number n j) x : ℂ)) i i).re = _
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re]

def Matches (Q : Complete O (size n)) : Prop :=
  ∀ i j, Q.p (number n j) (inputs L n i) = (matrix (Laboratory.tables L) b n (inputs L n i) j j).re

theorem everywhere (Q : Complete O (size n)) (agree : Matches D b n Q) (x) (j) :
    (recording D n Q x j j).re = (matrix (Laboratory.tables L) b n x j j).re := by
  rw [outcome]
  exact LinearMap.congr_fun (show Q.p (number n j) =
    RegisterReadout.output (matrix (Laboratory.tables L) b n) j from (inputs L n).ext (fun i => agree i j)) x

theorem prepared (ball : ⇑K '' S = unitBall 2) (aligned : RegisterModel.Aligned C K b)
    (Q : Complete O (size n)) (agree : Matches D b n Q) (i) :
    RegisterProbes.basis (Laboratory.tables L) b n i ∈ (O).states := by
  have eq := RegisterReadout.total (Laboratory.tables L) b (L.tests (size n)).weight
    (recording D n Q) (by
      intro x hx
      simp only [outcome]
      exact ((number n).sum_comp (fun k => Q.p k x)).trans (Q.total x hx))
    (fun _ _ x _ j => everywhere D b n Q agree x j)
  refine ⟨RegisterProbes.physical (Laboratory.tables L) b n (physical_site b ball aligned) i,?_⟩
  rw [eq]
  change (matrix (Laboratory.tables L) b n _).trace.re = 1
  rw [RegisterProbes.trace_one,Complex.one_re]

end
end Theory.MeasuredRegisters

namespace Theory.RegisterProbes
noncomputable section
open Set StateCount ManyTables ManyBitPauli RegisterCalibration StateAutomorphisms
open Laboratory Reconstruction WeightedReachability
open scoped ComplexOrder

variable {F : ℕ → StateCount.System} {U : Tomography F} {L : Labs U} (D : Dynamics L)

/-- The normalized states span the full space at every size. -/
theorem normalization (k : ℕ) :
    (observed D k).states = Apart.base (L.tests k).weight ∧
      Submodule.span ℝ (observed D k).states = ⊤ :=
  ⟨rfl,base_spans (L.tests k).weight⟩

theorem registers : ∀ n, 1 ≤ n →
    (observed D (size n)).states = Apart.base (L.tests (size n)).weight :=
  fun n _ => (normalization D (size n)).1

variable (T : Tables F) (b : Sites F) (n : ℕ)
local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

/-- It suffices to test the outputs on a basis. -/
theorem routing (f g : Module.End ℝ E)
    (agree : ∀ i, ∀ e ∈ (observed D (size n)).effects,
      e (f (basis T b n i)) = e (g (basis T b n i))) :
    Products T b (n := n) fun x => matrix T b n (f x) = matrix T b n (g x) := by
  have h : f = g := (basis T b n).ext fun i =>
    Postselection.recognized (L.tests (size n)) (agree i)
  rw [h]
  exact fun _ _ _ _ => rfl

end
end Theory.RegisterProbes
