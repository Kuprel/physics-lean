import math.Thermal

/-!
# Work in a unitarily driven finite system

E and F list the initial and final energies with multiplicities. U is the
propagator in those two energy bases. In the time-reversed bases, reversing
the propagation and conjugating the amplitudes gives the transpose of U.
All transitions with the same work contribute to the same probability mass.
We use k_B = 1 and positive inverse temperature.
-/
namespace Theory.WorkStatistics
open Real Matrix Thermal
noncomputable section

variable {I : Type} [Fintype I]

def freeEnergy (E : I → ℝ) (β : ℝ) := -log (partition E 1 (1/β)) / β

def joint (E : I → ℝ) (β : ℝ) (U : Matrix I I ℂ) (i j : I) :=
  gibbs E 1 (1/β) i * ‖U j i‖ ^ 2

def mass (E F : I → ℝ) (β : ℝ) (U : Matrix I I ℂ) (w : ℝ) :=
  ∑ i, ∑ j, if F j - E i = w then joint E β U i j else 0

variable [Nonempty I] {β : ℝ} (E F : I → ℝ) (U : Matrix I I ℂ)

theorem joint_nonneg (i j : I) : 0 ≤ joint E β U i j :=
  mul_nonneg (gibbs_pos _ _ _ i).le (sq_nonneg _)

theorem normalized [DecidableEq I] (β : ℝ) (hu : Uᴴ * U = 1) :
    ∑ i, ∑ j, joint E β U i j = 1 := by
  have col (i : I) : ∑ j, ‖U j i‖ ^ 2 = 1 := by
    have e := congrArg (fun X : Matrix I I ℂ => X i i) hu
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,← Complex.ofReal_sum,one_apply_eq] at e
    exact_mod_cast e
  simp only [joint,← Finset.mul_sum,col,mul_one,gibbs_sum]

omit [Nonempty I] in
theorem reverse_unitary [DecidableEq I] (hu : Uᴴ * U = 1) : (Uᵀ)ᴴ * Uᵀ = 1 := by
  have h := congrArg Matrix.transpose (show U * Uᴴ = 1 from mul_eq_one_comm.mp hu)
  rw [show (Uᵀ)ᴴ = (Uᴴ)ᵀ by ext; rfl]
  simpa [transpose_mul] using h

private theorem canonical (hb : 0 < β) (i : I) :
    gibbs E 1 (1/β) i = exp (β * (freeEnergy E β - E i)) := by
  rw [freeEnergy,show β * (-log (partition E 1 (1/β)) / β - E i) =
    -E i / (1 * (1/β)) - log (partition E 1 (1/β)) by field_simp; ring]
  rw [exp_sub,exp_log (partition_pos _ _ _)]
  rfl

theorem reversal (hb : 0 < β) (i j : I) :
    joint E β U i j =
      exp (β * (F j - E i - (freeEnergy F β - freeEnergy E β))) * joint F β Uᵀ j i := by
  rw [joint,joint,canonical E hb,canonical F hb,transpose_apply,← mul_assoc,← exp_add]
  congr 2
  ring

/-- Crooks' theorem as an equality of masses, valid also for forbidden work. -/
theorem crooks (hb : 0 < β) (w : ℝ) :
    mass E F β U w =
      exp (β * (w - (freeEnergy F β - freeEnergy E β))) * mass F E β Uᵀ (-w) := by
  unfold mass
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : F j - E i = w
  · rw [ite_eq_left h,ite_eq_left (show E i - F j = -w by linarith),reversal E F U hb,h]
  simp [h,show E i - F j ≠ -w by intro e; apply h; linarith]

variable [DecidableEq I]

theorem jarzynski (hb : 0 < β) (hu : Uᴴ * U = 1) :
    ∑ i, ∑ j, joint E β U i j * exp (-β * (F j - E i)) =
      exp (-β * (freeEnergy F β - freeEnergy E β)) := by
  have rev := normalized F Uᵀ β (reverse_unitary U hu)
  rw [Finset.sum_comm] at rev
  conv_rhs => rw [← mul_one (exp _),← rev]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [reversal E F U hb,mul_right_comm,← exp_add]
  congr 2
  ring

/-- The tangent bound for the exponential gives the mean work inequality. -/
theorem mean_work (hb : 0 < β) (hu : Uᴴ * U = 1) :
    freeEnergy F β - freeEnergy E β ≤ ∑ i, ∑ j, joint E β U i j * (F j - E i) := by
  let d := freeEnergy F β - freeEnergy E β
  have bd (i j : I) :
      joint E β U i j * (β*d + 1) - β * (joint E β U i j * (F j - E i)) ≤
      exp (β*d) * (joint E β U i j * exp (-β * (F j - E i))) := by
    have r := mul_le_mul_of_nonneg_left (add_one_le_exp (β*d + -β * (F j - E i)))
      (joint_nonneg (β := β) E U i j)
    rw [exp_add] at r
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => bd i j
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    normalized E U β hu,jarzynski E F U hb hu] at h
  rw [← exp_add,show β*d + -β * (freeEnergy F β - freeEnergy E β) = 0 by unfold d; ring,
    exp_zero] at h
  apply le_of_mul_le_mul_left _ hb
  change β * d ≤ _
  linarith

end
end Theory.WorkStatistics
