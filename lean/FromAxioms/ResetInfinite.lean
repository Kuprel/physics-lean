import FromAxioms.ResetLimit

/-!
# One field algebra for all continuum tests

Identify families that agree once a sufficiently large finite
set of modes has been included. This makes the canonical
anticommutators exact for every pair of vectors in L². The same
normalized positive functional works for all observables.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

namespace Family

def agree : RingCon bounded where
  r x y := ∀ᶠ i in atTop, x.val i = y.val i
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ => rfl
    symm := fun h => h.mono fun _ hi => hi.symm
    trans := fun h k => (h.and k).mono fun _ hi => hi.1.trans hi.2 }
  mul' := fun h k => (h.and k).mono fun _ hi => congrArg₂ (· * ·) hi.1 hi.2
  add' := fun h k => (h.and k).mono fun _ hi => congrArg₂ (· + ·) hi.1 hi.2

abbrev FieldAlg := agree.Quotient
def includeOp := agree.mkₐ ℂ

theorem onto : Function.Surjective includeOp := RingCon.mkₐ_surjective agree

instance : StarRing FieldAlg where
  star := Quotient.lift (fun x : bounded => includeOp (star x)) fun x y h =>
    agree.eq.mpr (show ∀ᶠ i in atTop, star (x.val i) = star (y.val i) from
      (show ∀ᶠ i in atTop, x.val i = y.val i from h).mono fun _ hi => congrArg star hi)
  star_involutive x := by
    obtain ⟨x,rfl⟩ := onto x
    exact congrArg includeOp (star_star x)
  star_mul x y := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact congrArg includeOp (star_mul x y)
  star_add x y := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact congrArg includeOp (star_add x y)

theorem inc_star (x : bounded) : star (includeOp x) = includeOp (star x) := rfl

instance : StarModule ℂ FieldAlg where
  star_smul r x := by
    obtain ⟨x,rfl⟩ := onto x
    rw [← map_smul,inc_star,star_smul,map_smul,inc_star]

theorem respect (x y : bounded) (h : agree x y) : expectation x = expectation y := by
  have he : ∀ᶠ i in atTop, x.val i = y.val i := h
  exact tendsto_nhds_unique ((converges x).congr' (f₂ := eval y)
    ((large he).mono fun i hi => congrArg (model i).ω hi)) (converges y)

def state : FieldAlg →ₗ[ℂ] ℂ where
  toFun := Quotient.lift expectation respect
  map_add' x y := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    exact map_add expectation x y
  map_smul' r x := by
    obtain ⟨x,rfl⟩ := onto x
    rw [← map_smul]
    exact map_smul expectation r x

theorem state_inc (x : bounded) : state (includeOp x) = value x := rfl

def continuum : Rep where
  A := FieldAlg
  ω := state
  unit := by
    rw [← map_one includeOp,state_inc]
    exact exact_value (Eventually.of_forall fun i => (model i).unit)
  pos x := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨a,ha,he⟩ := square_limit x
    rw [inc_star,← map_mul,state_inc]
    exact ⟨a,ha,he.limUnder_eq⟩
  create := includeOp.toLinearMap.comp creator

theorem full_vacuum : VacuumOn continuum univ := by
  constructor
  · intro u v
    change includeOp (creator u) * includeOp (creator v) +
      includeOp (creator v) * includeOp (creator u) = 0
    rw [← map_mul includeOp,← map_mul includeOp,← map_add includeOp,← map_zero includeOp]
    apply agree.eq.mpr
    exact Eventually.of_forall fun i => (represents i).anti u v
  · intro u _ v _
    change includeOp (creator v) * star (includeOp (creator u)) +
      star (includeOp (creator u)) * includeOp (creator v) = ⟪u,v⟫_ℂ • (1 : FieldAlg)
    rw [inc_star,← map_mul includeOp,← map_mul includeOp,← map_add includeOp,← map_one includeOp,← map_smul]
    apply agree.eq.mpr
    filter_upwards [contains u,contains v] with i hu hv
    exact (represents i).car _ hu _ hv
  · intro u _ v _
    change state (includeOp (creator v) * star (includeOp (creator u))) = _
    rw [inc_star,← map_mul,state_inc]
    apply exact_value
    filter_upwards [contains u,contains v] with i hu hv
    exact (represents i).pair _ hu _ hv

end Family


end
end FromAxioms.LocalReset
