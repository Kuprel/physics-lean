import math.PairTables
import math.QuantumProducts

namespace Theory.PairTables

open Set Matrix ThreeDimensions TwoBits BitCoords StateCount
open scoped TensorProduct

noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {A P : StateCount.System} (C : WeightedChart A S)
  (L : LocalTables A A P) (K : V ≃ᵃ[ℝ] (Coord n → ℝ))

local notation "𝟙" => AffineMap.const ℝ V (1 : ℝ)

/-- local tomography and independent preparations listed separately, for the premise audit. -/
theorem product_odds_of_parts (T : LocalTomography A A P) (h : ProductPreparations T)
    (hK : K '' S = unitBall n) (hp : LocalOddsNonneg C (T.withProducts h)) :
    ∀ ω ∈ pairStates C (T.withProducts h) K, ∀ e f,
      IsMeasurement e → IsMeasurement f → 0 ≤ odds ω e f :=
  pairStates_products C _ K hK hp
end
end Theory.PairTables
