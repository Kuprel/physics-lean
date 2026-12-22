import math.SchwingerTube
import physics.ChainLaw

/-!
# Polynomial continuation of finite correlations

Addition and multiplication are carried out inside the open tube.
Only after the subtractions do we take a distributional boundary.
This avoids any product of distributions on the real edge.
-/
namespace Theory.SchwingerTube
open Filter Topology
open FiniteTube (axis Bound)
open FiniteIdentity (Distribution Moments Represents)
open SchwingerUniqueness (Regular FullSupport)
open HeatWords (domain)
open SmearFourth (Weak)
noncomputable section
variable {ι : Type} [Fintype ι]
  {W V : (ι → ℂ) → ℂ} {M N : Moments ι}

theorem chain {t : ℝ} (ht : Weak t) (j : ι) (v u : FieldProducts.Packet)
    (w : List (ScalarChain.Slab ι)) : Continues (ChainTube.moment ht j v u w) := by
  let A := ScalarTransfer.build ht
  obtain ⟨d,h⟩ := ChainTube.family A j v u w
  exact ⟨ChainTube.continuation A j v u w,⟨ChainTube.holomorphic A j v u w,
    d,FiniteTube.growth h⟩,ChainTube.euclidean A j v u w⟩

end
end Theory.SchwingerTube
