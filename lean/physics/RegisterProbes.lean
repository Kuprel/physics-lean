import math.RegisterObservations
import math.RegisterProbes
import physics.RegisterReadout

namespace Theory.RegisterProbes
noncomputable section
open Set StateCount ManyTables ManyBitPauli RegisterCalibration StateAutomorphisms
open Laboratory Reconstruction WeightedReachability
open scoped ComplexOrder

variable {F : ℕ → StateCount.System} {U : Tomography F} {L : Labs U} (D : Dynamics L)

variable (T : Tables F) (b : Sites F) (n : ℕ)
local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

/-- The readout and weight used for reconstruction need no off-diagonal
matrix calibration. Compare only probabilities on this same finite list. -/
theorem readout (C : E →ₗ[ℝ] M)
    (record : Axioms.A3 (observed D (size n)) C)
    (prepared : ∀ i, basis T b n i ∈ (observed D (size n)).states)
    (agree : ∀ i j, (C (basis T b n i) j j).re =
      (matrix T b n (basis T b n i) j j).re) :
    (observed D (size n)).states = preparations T b n ∧
      Axioms.A3 (observed D (size n)) (matrix T b n) := by
  refine ⟨preparations_eq T b _ (L.tests (size n)).weight rfl
    ((weight_iff T b n _).mpr fun i => (prepared i).2),RegisterReadout.read T b _ C record ?_⟩
  intro a ha x hx j
  exact (on_basis T b n (RegisterReadout.output C j)
    (RegisterReadout.output (matrix T b n) j)).mpr (fun i => agree i j) a ha x hx

/-- Supply the entire equipment field using a finite set of measured
probabilities for each width. -/
theorem equipment (G : PairFromModel.Changes) (J : PairWigner.Chart)
    (C : ∀ k, (F (size k)).Space →ₗ[ℝ] Register (k+1))
    (prepared : ∀ k, 1 ≤ k → ∀ i, basis T b k i ∈ (observed D (size k)).states)
    (agree : ∀ k, 1 ≤ k → ∀ i j, (C k (basis T b k i) j j).re =
      (matrix T b k (basis T b k i) j j).re)
    (a2 : ∀ k, 1 ≤ k → Axioms.A2 (observed D (size k)))
    (a3 : ∀ k, 1 ≤ k → Axioms.A3 (observed D (size k)) (C k))
    (pairAccess : IdlePlacement.PairAccess T (observed D) b G J) :
    MeasurementMixtures.Equipment T b G J (observed D) where
  states k hk := (readout D T b k _ (a3 k hk) (prepared k hk) (agree k hk)).1
  read k hk := (readout D T b k _ (a3 k hk) (prepared k hk) (agree k hk)).2
  before := a2
  pair := pairAccess
end
end Theory.RegisterProbes
