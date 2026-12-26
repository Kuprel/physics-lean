import CheckFirstZero

/-!
# A sufficient test on six axial energy readings

Each radius uses three axial values at the corresponding Euclidean
distances. The constant part cancels separately in each triple. A
weighted drop within the square-root search region forces a negative
spatial response in that same region.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {n : ℕ} {x y D : ℝ}

def axialTriple (n : ℕ) (s : ℝ) :=
  let t := stamp n
  M.energyPair (radius t s) - 2*M.energyPair (radius (t+1) s) + M.energyPair (radius (t+2) s)

def RadialDrop (D : ℝ) (n : ℕ) :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ y^2 ≤ D*stamp n ∧
    y^5*M.axialTriple n y < x^5*M.axialTriple n x

end MatchedModel

end
end WilsonPublicCheck
