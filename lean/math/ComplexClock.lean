import math.HeatWords
import math.SlabMoments
import math.PacketUniqueness

/-!
# The complex time semigroup

The real unitary group commutes with the heat semigroup. Continue
the heat commutation identity in one variable and take strong limits
on the real axis. The resulting closed-half-plane operators add their
times and taking adjoints reflects the real coordinate.
-/
namespace Theory.ComplexClock
open Filter Topology Complex

open scoped InnerProductSpace ComplexConjugate
noncomputable section

def mirror (z : ℂ) := -conj z

@[simp] theorem mirror_im (z : ℂ) : (mirror z).im = z.im := by simp [mirror]
@[simp] theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by simp [mirror]

end
end Theory.ComplexClock
