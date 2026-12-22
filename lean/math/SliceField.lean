import math.SliceMoments
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The field on a time slice

We use bounded continuous profiles, with physical test function
g(x)/(1+|x|)². This norm controls the sampling estimates and allows
a common domain for all time sections of a spacetime Schwartz test.
-/
namespace Theory.SliceField
open QuarticLattice Finset SliceMoments
open BulkDistribution (coord weight wp)

open SchwingerLimit (along refines)
open QuarticTori (sizes)
open PolynomialComparison (X)
open SmearFourth (E)
open Filter Topology
noncomputable section
variable {n : ℕ} {t M : ℝ}

abbrev Profile := BoundedContinuousFunction ℝ ℝ
abbrev limit := along sizes

def sample (g : Profile) : Samples := fun _ j => weight (coord j) * g (coord j)

theorem bounded (g : Profile) : All ‖g‖ (sample g) := by
  intro n j
  rw [sample, abs_mul, abs_of_pos (wp _)]
  exact mul_le_mul_of_nonneg_left (by simpa using g.norm_coe_le_norm (coord j)) (wp _).le

theorem approx (s : ℝ) :
    Tendsto (fun n => coord (BulkTransport.round s n)) limit (𝓝 s) :=
  (BulkTransport.approx s).mono_left (refines _)

end
end Theory.SliceField
