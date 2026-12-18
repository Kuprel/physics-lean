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
test and a realizing Wilson construction. Success along a continuum
trajectory remains to be established.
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

theorem physical_exp {S D P n q : ℕ+} (b : n.val ≤ S.val*D.val) (e : 2*q.val = P.val*D.val) :
    Real.exp (-exponent*q.val/(2*n.val)) ≤ Real.exp (-(exponent/(4*S.val))*P.val) := by
  have t : (n.val:ℝ) ≤ S.val*D.val := by exact_mod_cast b
  have u : 2*(q.val:ℝ) = P.val*D.val := by exact_mod_cast e
  have r : (0:ℝ) < n.val := by exact_mod_cast n.pos
  have p : (0:ℝ) < S.val := by exact_mod_cast S.pos
  rw [Real.exp_le_exp,← neg_div,div_mul_eq_mul_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  have a : (P.val:ℝ)*n.val ≤ 2*q.val*S.val := by
    rw [u,mul_assoc,mul_comm (D.val:ℝ)]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  linarith only [mul_le_mul_of_nonneg_left a exponent_pos.le]

theorem cubeTest_iff (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ) (n : ℕ+) :
    CubeTest ν β n ↔ defect (Z ν β) (cube n) ≤ 1/75 := by
  have p := partition_positive (2*n) ν β
  rw [CubeTest,defect,loss,show both (cube n) = cube (2*n) from rfl,
    cube_Z,cube_Z,sub_le_comm,le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem seed_bound (c : WilsonTrajectory B C) {S : ℕ+} {m N : ℕ}
    (d : 2*S.val ≤ (C.period m).val) {n : ℕ+} (b : n.val ≤ S.val*(C.denominator N).val)
    (t : CubeTest C.haar (C.beta N m) n) :
    vacuumError C N m ≤ Real.exp (-(exponent/(4*S.val))*(C.period m).val) := by
  have := C.probability
  have := C.invariantHaar
  let q := halfSide (extent_eq c N m)
  have a : 2*q.val = (C.period m).val * (C.denominator N).val := by
    rw [← PNat.mul_coe]
    exact congrArg PNat.val (halfSide_eq (extent_eq c N m))
  rw [vacuumError,shortfall_axial (extent_eq c N m)]
  exact ((transfer C.haar (C.beta N m)).exponential ((cubeTest_iff _ _ _).mp t)
    (physical_large d b a) timeAxis).trans (physical_exp b a)

theorem test_exponential (c : WilsonTrajectory B C) (u : BoundedCubeTest C) :
    ExponentialShortfall C := by
  obtain ⟨S,h⟩ := u
  have p : (0:ℝ) < S.val := by exact_mod_cast S.pos
  refine ⟨exponent/(4*S.val),1,div_pos exponent_pos (by positivity),by norm_num,?_⟩
  apply (h.and_eventually (C.periodStrict.tendsto_atTop.eventually
    (eventually_ge_atTop (2*S.val)))).mono
  rintro m ⟨v,w⟩
  apply v.mono
  rintro N ⟨n,b,t⟩
  rw [one_mul]
  exact seed_bound c w b t

/-- One verified construction with successful tests per group suffices.
It does not have to be every trajectory allowed by the bare intervals. -/
theorem november_of_one_test
    (source : ∀ (g : GaugeGroup), g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
      run.Realizes B ∧ BoundedCubeTest run.family) :
    NovemberTarget := by
  intro G
  obtain ⟨B,run,a,t⟩ := source G.val G.property
  obtain ⟨D,V,r,h⟩ := a.2
  obtain ⟨k,hk,e⟩ := test_of_exponential (test_exponential a.1 t)
  obtain ⟨M,v⟩ := partition_select (G := G) a D V r h hk e
  obtain ⟨z,p,u⟩ := M.spectrum_facts
  exact ⟨M,z,p,u,WilsonDyadic.rate k,WilsonDyadic.rate_pos (by positivity),v⟩

/-- A sufficient statement using exactly the public existence type. -/
theorem november_of_test (construction : NovemberExistence)
    (estimate : ∀ (g : GaugeGroup), g.IsSimple → ∀ {B : Maxwell.Reference g}
      {run : Construction g}, run.Realizes B → BoundedCubeTest run.family) :
    NovemberTarget := by
  apply november_of_one_test
  intro g hg
  obtain ⟨B,run,r⟩ := construction g hg
  exact ⟨B,run,r,estimate g hg r⟩

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.cubeTest_iff
#print axioms WilsonPublicCheck.Reflected.seed_bound
#print axioms WilsonPublicCheck.Reflected.test_exponential
#print axioms WilsonPublicCheck.Reflected.november_of_one_test
#print axioms WilsonPublicCheck.Reflected.november_of_test
