import math.RegisterObservations
import math.MeasuredRegisters
import physics.ReadoutReconstruction
import math.PairProbes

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

/-- The remaining comparison is made on the measured state basis.
The readout must use the same choice of ports as the implemented gates. -/
def Ports (G : PairFromModel.Changes) (J : PairWigner.Chart) : Prop :=
  IdlePlacement.PairAccess (Laboratory.tables L) (observed D) b G J ∧
    ∃ Q : ∀ n, Complete (observed D (size n)) (size n),
      ∀ n, 1 ≤ n → Axioms.A3 (observed D (size n)) (recording D n (Q n)) ∧
        Matches D b n (Q n)

theorem records (ball : ⇑K '' S = unitBall 2) (aligned : RegisterModel.Aligned C K b)
    {G : PairFromModel.Changes} {J : PairWigner.Chart} (ports : Ports D b G J) :
    ReadoutReconstruction.Records D b G J := by
  obtain ⟨access,Q,h⟩ := ports
  exact ⟨access,fun n => recording D n (Q n),fun n hn => (h n hn).1,
    fun n hn => prepared D b n ball aligned (Q n) (h n hn).2,
    fun n hn i j => everywhere D b n (Q n) (h n hn).2 _ j⟩
end
end Theory.MeasuredRegisters
