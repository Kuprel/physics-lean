import math.ResetMode
import math.ResetChart
import math.ResetCAR
import math.SheetReadout

/-!
# The encoding and measurement share a single local mode

Normalize the smearing in the affine coordinate, with zero extension
outside the interval. The click effect is a noisy occupation test
with dark count and miss probabilities both 1/4. No postselection.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open Fano

def click (b : Bool) : ℝ := if b then 3/4 else 1/4
def response (b y : Bool) := if y then click b else 1-click b

theorem effect {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {a : A}
    (h : Mode a) (b : Bool) :
    reset a b ((1/4:ℂ) • (1:A) + (1/2:ℂ) • (star a*a)) = (click b : ℂ) • (1:A) := by
  have he : ∀ X Y : A, ∀ r t : ℂ,
      reset a b (r • X + t • Y) = r • reset a b X + t • reset a b Y := by
    intro X Y r t
    cases b <;> simp [reset,erase,mul_add,add_mul,smul_add] <;> abel
  rw [he,h.unital,h.bit]
  cases b <;> norm_num [click]
  module

theorem channel : (∀ b y, 0 ≤ response b y) ∧ (∀ b, ∑ y, response b y = 1) := by
  constructor
  · intro b y
    cases b <;> cases y <;> norm_num [response,click]
  · intro b
    simp [response]

end
end Theory.LocalReset
