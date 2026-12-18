import CheckDensity

/-!
# Rotation covariance and exchange for a pair of stress insertions
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

open WilsonLaplace
open scoped ContDiff
variable {x : Spacetime} {r : ℝ}

def responses (x : Spacetime) (a b c d : Axis) :=
  two (T:=T) (E.tensor a b) (E.tensor c d) x

def column (i : Axis) (x : Spacetime) :=
  E.responses x i timeAxis timeAxis timeAxis

include E in
theorem exchange (p : x ≠ 0) (q v : C.Token) :
    two (T:=T) q v x = two (T:=T) v q (-x) := by
  have j := E.perm_read (away_good p q v) (List.Perm.swap _ _ [])
  have z : Good ([(0,v),(x,q)] : Raw C) := by simp [Good,p.symm]
  rw [two,two,atPoint,atPoint,j,← stationary E.lattice E.readings _ z (-x)]
  simp only [move,List.map_cons,List.map_nil,add_neg_cancel,zero_add]

theorem turn_inverse (p : x ≠ 0) (R : Ward.Rotation) (q v : C.Token) :
    two (T:=T) q v (rot R⁻¹ x) = two (T:=T) (E.spin R q) (E.spin R v) x := by
  have e : rot R (rot R⁻¹ x) = x := by
    rw [rot,rot,← WilsonAxes.product,Matrix.UnitaryGroup.inv_val,
      Matrix.mem_unitaryGroup_iff.mp R.property,identity_apply]
  have b : rot R⁻¹ x ≠ 0 := by
    intro a
    rw [a,map_zero] at e
    exact p e.symm
  have j := E.turn_point R (away_good b q v)
  rw [e,turnWord,List.map_cons,List.map_nil,map_zero] at j
  exact j.symm

theorem expand_last (p : x ≠ 0) (R : Ward.Rotation) (q : C.Token) (c d : Axis) :
    two (T:=T) q (E.spin R (E.tensor c d)) x =
      ∑ k, ∑ l, (R.val k c * R.val l d) * two (T:=T) q (E.tensor k l) x := by
  rw [E.exchange p]
  have h := (point_good _ _ _).mp (away_good (neg_ne_zero.mpr p) (E.tensor c d) q)
  rw [two,E.rotated_tensor R c d _ h]
  simp only [E.exchange p]
  rfl

theorem responses_turn (p : x ≠ 0) (R : Ward.Rotation) (a b c d : Axis) :
    E.responses (rot R⁻¹ x) a b c d =
      ∑ i, ∑ j, (R.val i a * R.val j b) *
        (∑ k, ∑ l, (R.val k c * R.val l d) * E.responses x i j k l) := by
  have h := (point_good _ _ _).mp (away_good p (E.tensor a b) (E.spin R (E.tensor c d)))
  rw [responses,E.turn_inverse p,two,E.rotated_tensor R a b _ h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg ((R.val i a * R.val j b) * ·) (E.expand_last p R (E.tensor i j) c d)

theorem responses_even (p : x ≠ 0) (a b c d : Axis) :
    E.responses (-x) a b c d = E.responses x a b c d := by
  let R : Ward.Rotation := ⟨-1, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simp⟩
  have e : rot R⁻¹ x = -x := by
    rw [rot,Matrix.UnitaryGroup.inv_val]
    change Matrix.toEuclideanLin (star (-1 : Matrix Axis Axis ℝ)) x = _
    rw [star_neg,star_one,map_neg,LinearMap.neg_apply,identity_apply]
  have v := E.responses_turn p R a b c d
  rw [e] at v
  simpa [R,Matrix.one_apply,ite_mul,mul_ite] using v

theorem responses_swap (p : x ≠ 0) (a b c d : Axis) :
    E.responses x a b c d = E.responses x c d a b :=
  (E.exchange p _ _).trans (E.responses_even p c d a b)

theorem angular (p : x ∈ above timeAxis) (s : ContDiffAt ℝ ∞ E.density x)
    (i : Axis) (a : i ∈ side timeAxis) :
    x timeAxis * WilsonLaplace.D i E.density x =
      x i * WilsonLaplace.D timeAxis E.density x + (-4)*E.column i x := by
  have b := nonzero_above p
  refine rotation_law (side_iff.mp a) s (E.responses x)
    (fun R => E.responses_turn b R _ _ _ _) ?_ ?_ (E.responses_swap b _ _ _ _)
  · simp only [responses,tensor,E.stress.symmetric timeAxis i]
  simp only [responses,tensor,E.stress.symmetric timeAxis i]

end EuclideanData

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.EuclideanData.responses_turn
#print axioms WilsonPublicCheck.Reflected.EuclideanData.angular
