import math.ScalarChain
import math.FiniteTube

/-!
# Joint complex-time continuation of scalar packet chains

The target on the imaginary axes is the actual limiting Euclidean
moment. The number of independent gap labels and the number of
middle packets are both arbitrary and need not agree.
-/
namespace Theory.ChainTube
open ScalarChain
open FieldProducts (Packet)

open TwoTimeLimit (height height_pos height_ge)

open Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem power (r n : ℕ) : height (r*n) = height n^r := by
  rw [height,height,Nat.mul_comm,pow_mul]

end
end Theory.ChainTube
