import math.MassCooling

/-!
# How two readings detect a hole above the lowest mass

Normalize the Laplace values at a lower bound m and multiply each
drop by the exponential of a candidate interval length η. Its
increments are nondecreasing. Even a sparse bounded subsequence
therefore forces the rescaled drops to be nonincreasing.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real LaplaceTests

variable {μ : Measure ℝ} {u : ℕ → ℝ} {F : ℝ → ℝ} {m η C : ℝ}

def defect (η : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  exp (η*(n+1:ℝ)) * (u n-u (n+1))

theorem defect_step (η : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    defect η u (n+1) - defect η u n =
      -(exp (η*(n+1+1:ℝ))) * change (exp (-η)) u n := by
  simp only [defect,change,margin,Nat.cast_succ]
  have e : exp (η*(n+1:ℝ)) = exp (η*(n+1+1:ℝ))*exp (-η) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e]
  ring

theorem convex_defect (h : regular μ) (s : μ (Iio m) = 0) (η : ℝ) :
    Monotone (fun n => defect η (value μ m) (n+1) - defect η (value μ m) n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [defect_step,defect_step]
  refine le_trans ?_ (mul_le_mul_of_nonpos_left (step_le h s _ n)
    (neg_nonpos.mpr (exp_pos _).le))
  rw [← mul_assoc,neg_mul _ (exp (-η)),← exp_add,Nat.cast_succ,
    show η*((n:ℝ)+1+1+1) + -η = η*(n+1+1:ℝ) by ring]

theorem convex_frequent (a : Monotone (fun n => u (n+1) - u n))
    (b : ∃ᶠ n in atTop, u n ≤ C) : Antitone u := by
  apply antitone_nat_of_succ_le
  intro n
  by_contra! f
  let d := u (n+1) - u n
  have p : 0 < d := sub_pos.mpr f
  have e : Tendsto (fun j : ℕ => ((j:ℝ)-n)*d+u n) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_atTop_add_const_right _ (-(n:ℝ)) tendsto_natCast_atTop_atTop).atTop_mul_const p)
  apply b
  filter_upwards [eventually_ge_atTop n,e.eventually (eventually_gt_atTop C)] with j h k
  apply not_le.mpr
  refine lt_of_lt_of_le k ?_
  clear k
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have t : d ≤ u (j+1)-u j := a h
    rw [Nat.cast_succ]
    linarith only [t,ih]

theorem defect_gap (h : regular μ) (s : μ (Iio m) = 0)
    (j : ∃ᶠ n in atTop, defect η (value μ m) n ≤ C) :
    μ (Ioo m (m+η)) = 0 := by
  have b := convex_frequent (convex_defect h s η) j
  apply (gap_iff_change h s).mpr
  refine (Eventually.of_forall fun n => ?_).frequently
  have k := sub_nonpos.mpr (b (Nat.le_succ n))
  rw [defect_step,neg_mul,neg_nonpos] at k
  exact nonneg_of_mul_nonneg_right k (exp_pos _)

end
end Theory.MassLaplace
