import CheckReference
import math.WilsonPropagation

/-!
# Joint costs for the two copies of a Wilson insertion

The same budget majorizes both configurations pointwise. The number
of sites a label can occupy is bounded by the cover cost times the
volume of a single cover box, independently of the torus.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d : ℕ} {F : Frame G d} {o : Site c} {P : Coefficient F c}
  {A : Hol G} {R : Rep G c} {κ B : ℝ} {n : ℕ}
open Real

open WilsonPacking
variable {w : ℝ} {H : Activities G c} {p : BudgetPoint}

theorem cover_volume (M : ℕ) (X : Support c) :
    X.card ≤ coverNumber M X * (2*M+1)^4 := by
  obtain ⟨D,h,z⟩ := coverNumber_realized M X
  have s (x : X) : ∃ y : D, separation y.val x.val ≤ M := by
    obtain ⟨y,b,v⟩ := halo_spec.mp (h.1 x.property)
    exact ⟨⟨y,b⟩,v⟩
  choose center cut using s
  let shift (x : X) := lift ((center x).val - x.val)
  have u (x : X) (i : Axis) : (shift x i).natAbs ≤ M :=
    (component_le _ i).trans (cut x)
  let f (x : X) : D × (Axis → Fin (2*M+1)) :=
    ⟨center x,fun i => ⟨(shift x i + M).toNat,by have := u x i; omega⟩⟩
  have v : Function.Injective f := by
    intro x y e
    have a : center x = center y := congrArg Prod.fst e
    have b : shift x = shift y := by
      funext i
      have k : (shift x i + M).toNat = (shift y i + M).toNat :=
        congrArg (fun w => (w.2 i).val) e
      have := u x i
      have := u y i
      omega
    have r := congrArg (wrap c) b
    simp only [shift,wrap_lift,a] at r
    exact Subtype.ext (sub_right_inj.mp r)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Axis,Fintype.card_fin,z]
    using Fintype.card_le_of_injective f v

theorem joint_charge (h : H.KBound p w) (U V : Config G c) (x : Site c) :
    Joint (work H p) p.supportExponent w
      (visit (footprint H) (charge H U) x) (visit (footprint H) (charge H V) x) := by
  obtain ⟨b,z,m⟩ := h
  have r (i) : joint (work H p) p.supportExponent
      (visit (footprint H) (charge H U) x) (visit (footprint H) (charge H V) x) i ≤
        if x ∈ (H.forced i).support then p.mass (H.forced i).support (b i) else 0 := by
    by_cases a : x ∈ (H.forced i).support
    · have g : x ∈ footprint H i := a
      rw [joint,visit,visit,ite_eq_left g,ite_eq_left g,ite_eq_left a,charge,charge,
        Complex.norm_real,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (max_le ((z i).2 U) ((z i).2 V)) (exp_pos _).le
    simp [joint,visit,footprint,a]
  have t := (m x).2.1.of_nonneg_of_le joint_pos r
  exact ⟨t,(t.tsum_le_tsum r (m x).2.1).trans (m x).2.2⟩

theorem joint_forced (r : P.remBound o R κ B) (U V : Config G c) :
    Joint (work R.activities R.p) R.p.supportExponent (κ*B)
      (fun i => P.forced i U) (fun i => P.forced i V) := by
  obtain ⟨a,b,z,_,t,k,_,⟨w,h,d⟩⟩ := r
  have y (i) : joint (work R.activities R.p) R.p.supportExponent
      (fun i => P.forced i U) (fun i => P.forced i V) i ≤
        R.p.mass (R.activities.forced i).support (w i) :=
    mul_le_mul_of_nonneg_left (max_le ((d i).2 U) ((d i).2 V)) (exp_pos _).le
  have s := h.2.1.of_nonneg_of_le joint_pos y
  exact ⟨s,(s.tsum_le_tsum y h.2.1).trans
    (h.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) k.le))⟩

theorem gas_data (h : H.KBound p w) (a : w ≤ 1) (U : Config G c) :
    GasData (footprint H) (inventory H) (charge H U) := by
  refine ⟨fun i => (H.forced i).inventory_sup,fun i => (H.forced i).inventory_ne,?_,?_⟩
  · apply gas_paid h a U
    intro i
    rw [charge,Complex.norm_real]
    exact p.loMass _ _ (norm_nonneg _)
  exact fun x => (joint_charge h U U x).left.absolute p.exponent_pos.le

theorem half_allowance (A : History G) (m : ℕ) :
    A.levels.clock.forcedAllowance m ≤ 1/2 := by
  have h : 1 ≤ A.levels.clock.monitor m := one_le_exp (sq_nonneg _)
  have g : 1 ≤ (A.levels.clock.monitor m)^((1:ℝ)/5) :=
    Real.one_le_rpow h (by norm_num)
  rw [Calendar.forcedAllowance,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith only [g]) (add_one_le_exp _))

theorem step_price {w : ℝ} (a : 0 ≤ w) (b : w ≤ 1/2) : exp (-(2*w))+w ≤ 1 := by
  rw [exp_neg,← one_div,← le_sub_iff_add_le,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*w)) (by linarith : 0 ≤ 1-w))
  nlinarith

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.cover_volume
#print axioms WilsonPublicCheck.Blocking.joint_charge
#print axioms WilsonPublicCheck.Blocking.joint_forced
#print axioms WilsonPublicCheck.Blocking.gas_data
#print axioms WilsonPublicCheck.Blocking.half_allowance
#print axioms WilsonPublicCheck.Blocking.step_price
