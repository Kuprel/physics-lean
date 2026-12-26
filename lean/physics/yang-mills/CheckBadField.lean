import CheckStable
import math.WilsonFlagCost

/-!
# A probability event for the omitted-inventory test

Flag sets have measurable fibers and the signed sums are countable.
The original Wilson weight on a failing field pays an exponential
radius cost and a second penalty proportional to the number of flags.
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

variable {δ : ℝ} {k : ℕ} {Y T : Support c}

theorem flag_event (t : ℝ) (P : Support c → Prop) :
    MeasurableSet {U : Config G c | P (flags t U)} := by
  have e : {U : Config G c | P (flags t U)} =
      ⋃ J : {X : Support c // P X}, {U | flags t U = J.val} := by
    ext U
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨J,e⟩ => e.symm ▸ J.property⟩
  rw [e]
  exact MeasurableSet.iUnion fun J => flags_measurable_eq _ J.val

theorem drop_measurable (f : R.activities.ForcedFamily R.p) (J : Support c) :
    Measurable (fun U => dropFlags R U J) := by
  unfold dropFlags omitted
  apply Measurable.tsum
  intro b
  apply Measurable.ite
  · exact flag_event _ (fun D => Covers (footprint R.activities)
      (inventory R.activities) (D \ J) b)
  · exact Finset.measurable_fun_prod _ fun i _ =>
      Complex.continuous_ofReal.measurable.comp (f.meas i)
  exact measurable_const

def failure (o : Site c) (R : Rep G c) (δ : ℝ) (n : ℕ) :=
  {U : Config G c | ¬StableAt o R U δ n}

theorem failure_measurable (f : R.activities.ForcedFamily R.p) (o : Site c) (δ : ℝ) (n : ℕ) :
    MeasurableSet (failure o R δ n) := by
  suffices h : MeasurableSet {U : Config G c | StableAt o R U δ n} from h.compl
  let q (J : Support c) :=
    exp (δ * ↑(max n (coverNumber R.p.B (insert o J))))
  have e : {U : Config G c | StableAt o R U δ n} =
      ⋂ J : Support c, {U | J.Nonempty ∧ J ⊆ flags R.p.threshold U}ᶜ ∪
        {U | ‖dropFlags R U J‖ ≤ gas R U * q J} := by
    ext U
    simp only [StableAt,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_union,Set.mem_compl_iff,q]
    exact forall_congr' fun J => by tauto
  rw [e]
  exact MeasurableSet.iInter fun J =>
    (flag_event _ (fun D => J.Nonempty ∧ J ⊆ D)).compl.union
      (measurableSet_le (drop_measurable f J).norm
        ((Activities.gas_measurable f).mul_const (q J)))

def unitCost (p : BudgetPoint) (δ : ℝ) := (δ/2) / (((2*p.B+1)^4 : ℕ) : ℝ)

theorem unit_eq (p : BudgetPoint) (δ : ℝ) :
    unitCost p δ * (((2*p.B+1)^4 : ℕ) : ℝ) = δ/2 :=
  div_mul_cancel₀ _ (by positivity)

theorem unit_pos (p : BudgetPoint) (h : 0 < δ) : 0 < unitCost p δ := by
  unfold unitCost
  positivity

theorem failure_gas (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (b : 0 < δ) (y : δ/2 ≤ R.p.supportExponent)
    (e : U ∈ failure o R δ n) :
    gas R U < exp (-(δ/2)*n) *
      exp (-unitCost R.p δ * (flags R.p.threshold U).card) := by
  change ¬StableAt o R U δ n at e
  unfold StableAt at e
  push Not at e
  obtain ⟨J,_,u,q⟩ := e
  have k := anchor_volume (Y := J) (o := o) (n := 0)
    (M := R.p.B) (k := coverNumber R.p.B (insert o J)) ⟨Nat.zero_le _,le_rfl⟩
  exact bad_weight (fun i => (R.activities.forced i).inventory_sup)
    (fun i => (R.activities.forced i).inventory_ne)
    (charge_paid h a U) (fun i => cover_volume R.p.B (footprint R.activities i))
    (unit_pos R.p b).le ((unit_eq ..).trans_le y) k u (half_pos b).le
    (by rw [unit_eq]; linarith) q

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.drop_measurable
#print axioms WilsonPublicCheck.Blocking.failure_measurable
#print axioms WilsonPublicCheck.Blocking.failure_gas
