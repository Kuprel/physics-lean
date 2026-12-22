import math.PacketJoin
import math.PacketCost
import math.HeatWords

/-!
# Scalar packet chains of arbitrary finite length

A list of slabs specifies the middle packets, each with its duration
and the label of the incoming gap on the left. The last gap precedes
the terminal packet. Distinct labels give independent time variables.
The Euclidean target is an actual packet of translated Schwartz fields.
-/
namespace Theory.ScalarChain
open PacketJoin

open FieldProducts (Packet)

open TwoTimeLimit (height height_pos height_ge)

noncomputable section

structure Slab (ι : Type) where
  gap : ι
  fields : Packet
  duration : ℝ
  pos : 0 < duration
  fits : ThreePackets.Fits fields duration

variable {ι : Type} {t : ℝ} (j : ι) (v : Packet)

def assemble (s : ι → ℝ) : List (Slab ι) → Packet
  | [] => delay v (s j)
  | a::w => delay (join a.fields (assemble s w) a.duration) (s a.gap)

def axis (s : ι → ℝ) := fun i => -(s i:ℂ)*Complex.I

theorem amplify (n : ℕ) (k m : ℕ) (r s : ℝ) (p : 0 ≤ s)
    (h : height n^((m+1)*(k+1)) * s ≤ r) :
    height n^(m*(k+1)) * (4*height n*s) ≤ 4*r := by
  have a : m*(k+1)+1 ≤ (m+1)*(k+1) := by nlinarith
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (height_ge n) a) p
  rw [pow_succ] at b
  linarith only [b,h]

end
end Theory.ScalarChain
