import math.EventClockResidual
import math.EventClockSolver

/-!
# Finite checks of the reconstruction margins

Any two trial left inverses are allowed. Their residuals are included
in the inequalities. These inequalities certify both positive margins
and, after a perturbation, the invertibility tests on the unknown
exact table.
-/

namespace Theory.EventGeometry.Orbital.Solver
noncomputable section
open Matrix JacobiEvolution.Coupled Full
open scoped Matrix.Norms.Operator NNReal

theorem pack_bound (M : Mat) : ‖pack M‖ ≤ ‖M‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [pack,Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun j => |M i.1 j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i.2)).trans (row_sum M _)

theorem skew_bound (v : Axis) : ‖skew v‖ ≤ 2*‖v‖ := by
  have h (i : Fin 3) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  let r : ℝ≥0 := ⟨2*‖v‖,by positivity⟩
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ (r : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum,coe_nnnorm,Real.norm_eq_abs]
  change _ ≤ 2*‖v‖
  fin_cases i <;> simp [skew,Fin.sum_univ_three] <;> linarith [h 0,h 1,h 2]

theorem gap_test (B : Mat) (N : Matrix (Fin 3) Entries ℝ) {s : ℝ} (p : 0 < ‖N‖) (k : 0 ≤ s)
    (a : ‖1 - N * design B‖ + 2*‖N‖*s ≤ 1) : Gap B s := by
  intro Z w
  let v := coords Z
  have eq : skew v = Z := right w
  have e : design B *ᵥ v = pack (B*Z-Z*B) := by
    rw [design,LinearMap.toMatrix'_mulVec]
    change pack (B*skew v-skew v*B) = _
    rw [eq]
  have h : v = (1 - N * design B) *ᵥ v + N *ᵥ pack (B*Z-Z*B) := by
    rw [← e,sub_mulVec,one_mulVec,mulVec_mulVec]; abel
  have l := (congrArg norm h).le.trans ((norm_add_le _ _).trans
    (add_le_add (linfty_opNorm_mulVec _ _)
      ((linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
        (pack_bound _) p.le))))
  have z : ‖Z‖ ≤ 2*‖v‖ := eq ▸ skew_bound v
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [l,mul_le_mul_of_nonneg_right a (norm_nonneg v),
    mul_le_mul_of_nonneg_left z (mul_nonneg p.le k)]

theorem gain_test (B N : Mat) {g : ℝ} (p : 0 < ‖N‖)
    (a : ‖1 - N*B‖ + ‖N‖*g ≤ 1) : Gain B g := by
  intro X
  have h : X = (1 - N*B)*X + N*(B*X) := by rw [sub_mul,one_mul,Matrix.mul_assoc]; abel
  have l := (congrArg norm h).le.trans ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [l,mul_le_mul_of_nonneg_right a (norm_nonneg X)]

variable {p q : Snapshot} {s r e : ℝ}

theorem stable_test (c : Close p q e) (g : Gap p.1.B s) (f : Gain p.1.B r)
    (k : 2*e < s) (l : e < r) : Good q := by
  have kill (Z : Mat) (h : q.1.B*Z = 0) : Z = 0 := by
    have b := (norm_mul_le (p.1.B-q.1.B) Z).trans
      (mul_le_mul_of_nonneg_right c.B (norm_nonneg Z))
    rw [sub_mul,h,sub_zero] at b
    by_contra n
    exact (not_lt.mpr ((f Z).trans b)) (mul_lt_mul_of_pos_right l (norm_pos_iff.mpr n))
  constructor
  · apply mulVec_injective_iff_isUnit.mp
    intro x y h
    let Z : Mat := Matrix.of (fun i _ => x i-y i)
    have w : q.1.B * Z = 0 := by
      ext i j
      change (q.1.B *ᵥ (x-y)) i = 0
      rw [mulVec_sub,h,sub_self]
      rfl
    exact sub_eq_zero.mp (funext fun i => congrArg (fun M : Mat => M i 0) (kill Z w))
  intro Z a b
  have t := comm_norm (p.1.B-q.1.B) Z
  rw [sub_mul,mul_sub,b,show p.1.B * Z - Z * q.1.B - (Z * p.1.B - Z * q.1.B) =
    p.1.B * Z - Z * p.1.B by abel] at t
  by_contra n
  have v := mul_lt_mul_of_pos_right k (norm_pos_iff.mpr n)
  linarith only [v,g Z a,t,mul_le_mul_of_nonneg_right c.B (norm_nonneg Z)]

end
end Theory.EventGeometry.Orbital.Solver
