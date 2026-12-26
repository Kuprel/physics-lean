import CheckBadField

/-!
# An anchored maximum for exceptional Wilson fields

Only one omitted subset is needed. Take the largest actual omitted
sum, with a discount for the cost of connecting its flags to the
insertion. The maximum is zero on a configuration without flags.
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

def offer (o : Site c) (R : Rep G c) (δ : ℝ) (U : Config G c) (J : Support c) :=
  if J.Nonempty ∧ J ⊆ flags R.p.threshold U then
    exp (-(δ/2)*coverNumber R.p.B (insert o J)) * ‖dropFlags R U J‖ else 0

def peak (o : Site c) (R : Rep G c) (δ : ℝ) (U : Config G c) :=
  ⨆ J, offer o R δ U J

theorem le_peak (o : Site c) (R : Rep G c) (δ : ℝ) (U : Config G c) (J : Support c) :
    offer o R δ U J ≤ peak o R δ U := le_ciSup (Set.finite_range _).bddAbove J

theorem peak_nonneg (o : Site c) (R : Rep G c) (δ : ℝ) (U : Config G c) :
    0 ≤ peak o R δ U := by
  apply le_trans _ (le_peak o R δ U ∅)
  simp [offer]

theorem peak_measurable (f : R.activities.ForcedFamily R.p) (o : Site c) (δ : ℝ) :
    Measurable (peak o R δ) := by
  apply Measurable.iSup
  intro J
  unfold offer
  exact Measurable.ite (flag_event _ (fun D => J.Nonempty ∧ J ⊆ D))
    ((drop_measurable f J).norm.const_mul _) measurable_const

theorem peak_empty (h : flags R.p.threshold U = ∅) (o : Site c) (δ : ℝ) :
    peak o R δ U = 0 := by
  apply le_antisymm _ (peak_nonneg ..)
  apply ciSup_le
  intro J
  rw [offer,ite_eq_right]
  rintro ⟨a,b⟩
  exact a.ne_empty (Finset.subset_empty.mp (h ▸ b))

theorem peak_bound (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (b : 0 < δ) (y : δ/2 ≤ R.p.supportExponent) (o : Site c) (U : Config G c) :
    peak o R δ U ≤ exp (-unitCost R.p δ * (flags R.p.threshold U).card) := by
  apply ciSup_le
  intro J
  unfold offer
  split
  next e =>
    have k := anchor_volume (Y := J) (o := o) (n := 0)
      (M := R.p.B) (k := coverNumber R.p.B (insert o J)) ⟨Nat.zero_le _,le_rfl⟩
    have t := omission_cost (fun i => (R.activities.forced i).inventory_sup)
      (fun i => (R.activities.forced i).inventory_ne)
      (charge_paid h a U) (fun i => cover_volume R.p.B (footprint R.activities i))
      (unit_pos R.p b).le ((unit_eq ..).trans_le y) (n := 0) k e.2 (δ/2) (le_refl 0)
      (by rw [unit_eq,zero_add])
    simpa [dropFlags] using! t
  exact (exp_pos _).le

theorem peak_small (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (b : 0 < δ) (y : δ/2 ≤ R.p.supportExponent) (o : Site c) (U : Config G c) :
    peak o R δ U ≤ 1 :=
  (peak_bound h a b y o U).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (unit_pos R.p b).le) (Nat.cast_nonneg _)))

theorem peak_failure (h : 0 < R.eval U) (b : 0 < δ) (e : U ∈ failure o R δ n) :
    gas R U < exp (-(δ/2)*n) * peak o R δ U := by
  change ¬StableAt o R U δ n at e
  unfold StableAt at e
  push Not at e
  obtain ⟨J,r,u,q⟩ := e
  let k := coverNumber R.p.B (insert o J)
  have s : (δ/2)*n + (δ/2)*k ≤ δ*↑(max n k) := by
    have x : (n : ℝ) ≤ (↑(max n k) : ℝ) := by exact_mod_cast le_max_left n k
    have z : (k : ℝ) ≤ (↑(max n k) : ℝ) := by exact_mod_cast le_max_right n k
    nlinarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_peak o R δ U J) (exp_pos _).le)
  rw [offer,ite_eq_left ⟨r,u⟩,← mul_assoc,← exp_add,neg_mul,neg_mul,← neg_add,exp_neg,
    inv_mul_eq_div,lt_div_iff₀ (exp_pos _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr s) (gas_pos h).le) q

theorem peak_envelope (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (f : R.activities.ForcedFamily R.p) (b : 0 < δ)
    (y : δ/2 ≤ R.p.supportExponent) (o : Site c) :
    Envelope (peak o R δ) :=
  ⟨peak_measurable f _ _,1,fun U => (Real.norm_of_nonneg (peak_nonneg ..)).trans_le
    (peak_small h a b y o U)⟩

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.peak_measurable
#print axioms WilsonPublicCheck.Blocking.peak_empty
#print axioms WilsonPublicCheck.Blocking.peak_bound
#print axioms WilsonPublicCheck.Blocking.peak_failure
#print axioms WilsonPublicCheck.Blocking.peak_envelope
