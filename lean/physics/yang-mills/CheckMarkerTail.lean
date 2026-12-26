import CheckSupportRadius

/-!
# Distance tails in the actual coefficient of a Wilson insertion

The regular contribution is bounded as a function. The bare
coefficients of the marked gas are bounded in absolute sum,
before division by the ordinary gas.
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

theorem masked_cap {e : ℝ} {f : Config G c → ℂ} {p : BudgetPoint}
    (q : p.supBounds o X f e) (U : Config G c) :
    ‖masked p.threshold X f U‖ ≤ e := by
  by_cases h : Healthy p.threshold X U
  · rw [masked_eq _ _ _ _ h]
    exact q.2 U h [] (by simp) (by simp)
  rw [masked_ne _ _ _ _ h,norm_zero]
  exact q.1

theorem regular_tail (D : SectionData F) (s : P.Format o A R) (r : P.remBound o R κ B)
    (l : Agrees (inspected (D.footprint o)) U V)
    (e : Agrees (around o R.p.B n) U V) :
    ‖P.exponentialEntry o D R U - P.exponentialEntry o D R V‖ ≤
      2 * exp (-R.p.supportExponent*n) * B := by
  obtain ⟨a,b,_,z,t,_,⟨w,h,d⟩,_⟩ := r
  have m (i : ℕ) (p : coverNumber R.p.B (P.support i) < n) :
      P.maskedTerm R i U = P.maskedTerm R i V :=
    masked_local _ (s.smooth i).sites _ _ (agrees_mono e
      (inspected_cover (s.origin i) p.le))
  have g (i W) : ‖P.maskedTerm R i W‖ ≤ w i := masked_cap (d i) W
  have y := masked_local R.p.threshold
    (D.placed_local o (F.scaled R.p.threshold⁻¹ (F.core P.x))) U V l
  rw [Coefficient.exponentialEntry,Coefficient.exponentialEntry,y,add_sub_add_left_eq_sub]
  exact tail_bound (L := fun i => coverNumber R.p.B (P.support i))
    R.p.exponent_pos.le h.2.1 (h.2.2.trans (by linarith)) (fun i => g i U) (fun i => g i V) m

theorem forced_tail (s : P.Format o A R) (r : P.remBound o R κ B)
    (e : Agrees (around o R.p.B n) U V) :
    (∑' i, ‖P.forced i U - P.forced i V‖) ≤ 2*exp (-R.p.supportExponent*n)*(κ*B) := by
  obtain ⟨a,b,z,_,t,k,_,⟨w,h,d⟩⟩ := r
  let L (i) := coverNumber R.p.B (R.activities.forced i).support
  have m (i : ℕ) (p : L i < n) : P.forced i U = P.forced i V := by
    by_cases u : P.forced i = 0
    · rw [u]; rfl
    exact UsesFinal.allReads _ _ _ (s.supported i) U V
      (agrees_mono e (inspected_cover (s.carried i u) p.le))
  exact tail_variation (L := L) R.p.exponent_pos.le h.2.1
    (h.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) k.le))
    (fun i => (d i).2 U) (fun i => (d i).2 V) m

/-- With a healthy neighborhood of the insertion, any contributing
forced label must itself reach beyond that neighborhood. -/
theorem forced_remote (s : P.Format o A R) (r : P.remBound o R κ B)
    (e : ∀ x ∈ flags R.p.threshold U, n*(2*R.p.B+1) < separation o x) :
    Summable (fun i => ‖P.forced i U‖) ∧
      (∑' i, ‖P.forced i U‖) ≤ exp (-R.p.supportExponent*n)*(κ*B) := by
  obtain ⟨a,b,z,_,t,k,_,⟨w,h,d⟩⟩ := r
  let L (i) := coverNumber R.p.B (R.activities.forced i).support
  have j := covered_absolute (f := fun i => P.forced i U) (L := L)
    R.p.exponent_pos.le h.2.1 (fun i => (d i).2 U)
  refine ⟨j,?_⟩
  have m := (h.2.2.trans (mul_le_mul_of_nonneg_left (show b ≤ B by linarith) k.le))
  apply le_trans _ (mul_le_mul_of_nonneg_left m (exp_pos _).le)
  rw [← tsum_mul_left]
  apply j.tsum_le_tsum _ (h.2.1.mul_left _)
  intro i
  by_cases f : P.forced i U = 0
  · rw [f,norm_zero]
    exact mul_nonneg (exp_pos _).le (h.1 i)
  have g := s.carried i (fun y => f (by rw [y]; rfl))
  obtain ⟨x,hx⟩ := (R.activities.forced i).inventory_ne
  have l := cover_span R.p.B g ((R.activities.forced i).inventory_sup hx)
  have b := (s.forcing i U f).1
  have w' := e x (Finset.mem_inter.mp (b.symm ▸ hx)).2
  have v : (n:ℝ) ≤ (L i:ℝ) := by
    have q : n ≤ L i := le_of_not_gt fun t =>
      (not_lt_of_ge (l.trans (Nat.mul_le_mul_right _ t.le))) (by omega)
    exact_mod_cast q
  unfold BudgetPoint.mass
  rw [← mul_assoc,← exp_add]
  apply ((d i).2 U).trans (le_mul_of_one_le_left (d i).1 (one_le_exp ?_))
  unfold L at v
  linarith only [mul_le_mul_of_nonneg_left v R.p.exponent_pos.le]

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.regular_tail
#print axioms WilsonPublicCheck.Blocking.forced_tail
#print axioms WilsonPublicCheck.Blocking.forced_remote
