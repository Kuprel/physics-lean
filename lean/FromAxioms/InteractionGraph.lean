import FromAxioms.LocalPropagation

/-!
# Propagation for a finite-range, bounded-degree interaction graph

A unit of distance is one interaction range. The proof only uses a
one-sided bound on changes of the distance along an edge. The second
observable must commute with all generators at positive distance.
-/
namespace FromAxioms.LocalCommutator.Network
open Real
noncomputable section
variable {E ι : Type*} [NormedRing E] [StarRing E]

def reverse (N : Network E ι) : Network E ι where
  H := -N.H
  A i := -N.A i
  nbr := N.nbr
  localize i := by
    rw [Finset.sum_neg_distrib,show -N.H - -(∑ j ∈ N.nbr i, N.A j) = -(N.H - ∑ j ∈ N.nbr i, N.A j) by abel]
    exact (N.localize i).neg_left.neg_right
  skew i := by
    rw [Finset.sum_neg_distrib,show -N.H - -(∑ j ∈ N.nbr i, N.A j) = -(N.H - ∑ j ∈ N.nbr i, N.A j) by abel,star_neg,N.skew]

variable [NormedAlgebra ℝ E] [CompleteSpace E] [CStarRing E] [StarModule ℝ E] [Fintype ι]
    (N : Network E ι) (B : ℝ → E) (d : ι → ℝ)
    {v C J : ℝ} {Z : ℕ}

theorem bilateral (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hv : 0 ≤ v) (hc : 0 ≤ C)
    (speed_le : ∀ i, N.speed w i ≤ v)
    (evol : ∀ t, HasDerivAt B (comm N.H (B t)) t)
    (init : ∀ i, w i * ‖comm (N.A i) (B 0)‖ ≤ C)
    (i : ι) (zero : comm (N.A i) (B 0) = 0) (t : ℝ) :
    w i * ‖comm (N.A i) (B t)‖ ≤ C * (v*|t|) * exp (v*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact N.propagation w B hw hv hc speed_le evol init i zero ht
  have e (s : ℝ) : HasDerivAt (fun t => B (-t)) (comm N.reverse.H (B (-s))) s := by
    have h := (evol (-s)).scomp s (hasDerivAt_id' s).neg
    simpa [Function.comp_def,reverse,comm,sub_eq_add_neg,add_comm] using! h
  have m (j : ι) (x : E) : comm (N.reverse.A j) x = -comm (N.A j) x := by
    simp [reverse,comm,sub_eq_add_neg,add_comm]
  have h := N.reverse.propagation w (fun t => B (-t)) hw hv hc
    (fun j => by simpa [speed,reverse] using speed_le j) e
    (fun j => by simpa only [neg_zero,m,norm_neg] using init j) i
    (by rw [neg_zero,m,zero,neg_zero]) (neg_nonneg.mpr ht)
  simpa only [neg_neg,m,norm_neg,abs_of_nonpos ht] using h

omit [NormedAlgebra ℝ E] [CompleteSpace E] [CStarRing E] [StarModule ℝ E] [Fintype ι] in
theorem velocity (hj : 0 ≤ J) (bound : ∀ i, ‖N.A i‖ ≤ J)
    (degree : ∀ i, (N.nbr i).card ≤ Z)
    (range : ∀ i, ∀ j ∈ N.nbr i, d i - d j ≤ 1) (i : ι) :
    N.speed (fun j => exp (d j)) i ≤ 2*J*((Z:ℝ)*exp 1) := by
  unfold speed
  refine mul_le_mul (by gcongr; exact bound i) ?_ (by positivity) (by positivity)
  calc
    _ ≤ ∑ _j ∈ N.nbr i, exp 1 := Finset.sum_le_sum fun j h => by
      rw [← exp_sub]; exact exp_monotone (range i j h)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree i) (exp_pos _).le

theorem cone (hj : 0 ≤ J) (bound : ∀ i, ‖N.A i‖ ≤ J)
    (degree : ∀ i, (N.nbr i).card ≤ Z)
    (range : ∀ i, ∀ j ∈ N.nbr i, d i - d j ≤ 1)
    (hv : 2*J*((Z:ℝ)*exp 1) ≤ v)
    (evol : ∀ t, HasDerivAt B (comm N.H (B t)) t)
    (init : ∀ i, 0 < d i → Commute (N.A i) (B 0))
    (i : ι) (hi : 0 < d i) (t : ℝ) :
    ‖comm (N.A i) (B t)‖ ≤ 2*J*‖B 0‖ * (v*|t|) * exp (v*|t| - d i) := by
  have h0 (j) (h : 0 < d j) : comm (N.A j) (B 0) = 0 := sub_eq_zero.mpr (init j h).eq
  have h (j) : exp (d j) * ‖comm (N.A j) (B 0)‖ ≤ 2*J*‖B 0‖ := by
    by_cases hd : 0 < d j
    · rw [h0 j hd,norm_zero,mul_zero]; positivity
    refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (not_lt.mp hd))).trans ?_
    exact (comm_estimate _ _).trans (by gcongr; exact bound j)
  have e := N.bilateral B (fun j => exp (d j)) (fun j => exp_pos _) (le_trans (by positivity) hv)
    (by positivity : 0 ≤ 2*J*‖B 0‖) (fun j => (N.velocity d hj bound degree range j).trans hv)
    evol h i (h0 i hi) t
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _),mul_comm]
  exact e
end
end FromAxioms.LocalCommutator.Network
