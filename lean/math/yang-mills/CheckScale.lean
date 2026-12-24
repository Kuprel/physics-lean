import CheckTorus
import CheckPartition

/-!
# A single finite-size test for a continuum mass gap

For a fixed bare coupling let P(l) be the partition integral on
the four-dimensional periodic cube of side l lattice units. Test

    74 P(2n)^16 ≤ 75 P(4n).

A success at some n with n times the lattice spacing bounded above
by a common constant suffices on a cofinal sequence of periods,
and, at each such period, a cofinal sequence of cutoffs.

All decay and spectral estimates below are consequences of that
test and a realizing Wilson construction for the same gauge group.
Success along a continuum trajectory remains to be established, and it
depends on the group. The matrices O(3) × {±1} in U(4) fail the test at
every size once the coupling β is large, because the sign ±1 is a
separate ℤ₂ gauge field. The proof is not part of this library.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Reflected
open Wilson Wilson.ObservablePhases Mirror
open scoped Classical

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonBootstrap Rectangle
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- A test on just two finite tori, at one bare coupling. -/
def CubeTest (ν : Measure g.image) (β : ℝ) (n : ℕ+) : Prop :=
  74 * partition (2*n) ν β ^ 16 ≤ 75 * partition (2*(2*n)) ν β

/-- The successful side can vary. Its physical length must stay bounded
as we refine the mesh and take the volume to infinity. -/
def BoundedCubeTest (C : WilsonFamily g) : Prop :=
  ∃ S : ℕ+, ∃ᶠ m in atTop, ∃ᶠ N in atTop, ∃ n : ℕ+,
    n.val ≤ S.val * (C.denominator N).val ∧ CubeTest C.haar (C.beta N m) n

theorem physical_large {S D P n q : ℕ+} (d : 2*S.val ≤ P.val)
    (b : n.val ≤ S.val*D.val) (e : 2*q.val = P.val*D.val) :
    n ≤ q := by
  have := Nat.mul_le_mul_right D.val d
  rw [Nat.mul_assoc] at this
  change n.val ≤ q.val
  omega

theorem cubeTest_iff (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) (n : ℕ+) :
    CubeTest ν β n ↔ defect (Z ν β) (cube n) ≤ 1/75 := by
  have p := partition_positive (2*n) ν β
  rw [CubeTest,defect,loss,show both (cube n) = cube (2*n) from rfl,
    cube_Z,cube_Z,sub_le_comm,le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.cubeTest_iff
