import math.HarmonicRounding
import physics.WernerBound

/-!
# From a realizable polynomial to Werner locality

A single local zonal polynomial with a sufficiently large linear
coefficient suffices. Compactness gives the vector maximizer. The
Legendre bounds at that maximizer hold in every finite experiment.
The number of non-linear terms below matches the numerical filter,
whose final odd degree is 7999.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open Set WernerLocality

theorem transfer {r L : ℝ} (hr : 0 ≤ r) (c : Terms → ℝ)
    (margin : r + ∑ k, |c k| ≤ L)
    (model : ∀ m n (a : Fin m → Dir) (b : Fin n → Dir), Local (kernelTable L c a b)) :
    ProjectorLocal (NoisyBell.state r) ∧ r ≤ projectiveVisibility :=
  WernerBound.transfer hr (certificate c margin model)

end
end Theory.TangentScore
