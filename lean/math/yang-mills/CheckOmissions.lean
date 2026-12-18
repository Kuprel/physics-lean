import CheckAnchored

/-!
# A one-configuration test involving only the original flags

The omitted gas retains all measured coefficients and predicates.
Only the requested inventory changes. The test at a site is independent
of the chosen observable and of any second configuration.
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

def dropFlags (R : Rep G c) (U : Config G c) (J : Support c) :=
  omitted (footprint R.activities) (inventory R.activities) (flags R.p.threshold U)
    (charge R.activities U) J

def StableAt (o : Site c) (R : Rep G c) (U : Config G c) (δ : ℝ) (n : ℕ) :=
  ∀ J : Support c, J.Nonempty → J ⊆ flags R.p.threshold U →
    ‖dropFlags R U J‖ ≤ gas R U * exp (δ * ↑(max n (coverNumber R.p.B (insert o J))))

theorem charges_eligible (f : R.activities.ForcedFamily R.p) (U : Config G c) :
    Eligible (footprint R.activities) (inventory R.activities)
      (flags R.p.threshold U) (charge R.activities U) := by
  intro i y
  exact (f.permit i U fun t => y (by simp [charge,t])).1

theorem stable_healthy (δ : ℝ) (n : ℕ) (o : Site c)
    (h : flags R.p.threshold U = ∅) : StableAt o R U δ n := by
  intro J e s
  obtain ⟨x,t⟩ := e
  have := s t
  simp [h] at this

theorem stable_sector (h : R.activities.KBound R.p w) (f : R.activities.ForcedFamily R.p)
    (l : 0 ≤ w) (j : w ≤ 1/2) (a : 0 ≤ δ) (b : δ ≤ surplus R.p w)
    (z : 0 < R.eval U) (s : StableAt o R U δ n) (u : anchored o R.p.B n Y k) :
    ‖outsideGas R U Y‖ ≤ gas R U * exp ((δ + 2*w*(((2*R.p.B+1)^4 : ℕ) : ℝ))*k) := by
  let H := R.activities
  have d : δ + 2*w*(((2*R.p.B+1)^4 : ℕ) : ℝ) ≤ R.p.supportExponent := by
    unfold surplus at b
    linarith
  by_contra! q
  have m : ‖outsideGas R U ∅‖ = gas R U := by
    rw [outside_empty_eq,Complex.norm_real,Real.norm_of_nonneg (gas_pos z).le]
  rw [← m] at q
  obtain ⟨J,r,p,e,t,g⟩ := omission_witness (gas_data h (by linarith) U) (charges_eligible f U)
    (anchor_rule o n H R.p) (fun i => cover_volume R.p.B (footprint H i)) (by positivity)
    d a (step_price l j) (fun x => (joint_charge h U U x).left) u (anchor_volume u) q
  change ‖outsideGas R U ∅‖ * _ < ‖dropFlags R U J‖ at g
  rw [m] at g
  apply not_le_of_gt g
  apply (s J p e).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (max_le t.1 t.2)) a)) (gas_pos z).le

theorem stable_amplification (h : R.activities.KBound R.p w) (f : R.activities.ForcedFamily R.p)
    (l : 0 ≤ w) (j : w ≤ 1/2) (a : 0 ≤ δ) (b : δ ≤ surplus R.p w)
    (x : 0 < R.eval U) (y : 0 < R.eval V)
    (u : StableAt o R U δ n) (v : StableAt o R V δ n)
    (d : P.Format o A R) (s : growth P R U V Y T k) (m : n ≤ k) :
    amplification R U V Y T ≤ 2 * exp (2*((δ + 2*w*(((2*R.p.B+1)^4 : ℕ) : ℝ))*k)) := by
  have e : anchored o R.p.B n (Y ∪ T) k := ⟨m,growth_cover d s⟩
  have g := anchor_rule o n R.activities R.p
  have r := g.shrink Finset.subset_union_left e
  have t := g.shrink Finset.subset_union_right e
  have q (W : Config G c) (z : 0 < R.eval W) : ‖outsideGas R W ∅‖ = gas R W := by
    rw [outside_empty_eq,Complex.norm_real,Real.norm_of_nonneg (gas_pos z).le]
  rw [amplification,← q U x,← q V y]
  apply envelope_bound
  · rw [q U x]; exact gas_pos x
  · rw [q V y]; exact gas_pos y
  · rw [q U x]; exact stable_sector h f l j a b x u r
  · rw [q U x]; exact stable_sector h f l j a b x u t
  · rw [q V y]; exact stable_sector h f l j a b y v r
  · rw [q V y]; exact stable_sector h f l j a b y v t

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.charges_eligible
#print axioms WilsonPublicCheck.Blocking.stable_healthy
#print axioms WilsonPublicCheck.Blocking.stable_sector
#print axioms WilsonPublicCheck.Blocking.stable_amplification
