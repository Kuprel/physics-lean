import FromAxioms.WickEnergy
import FromAxioms.MomentComparison

/-!
# Hypercontractivity on each homogeneous Gaussian chaos

For an arbitrary finite covariance the even moments of a weighted sum
of Wick powers are controlled by its second moment. The constant is
independent of dimension, rank and the individual diagonal variances.
-/
namespace FromAxioms.WickMoments
open WickPolynomials WickEnergy StableTilt GibbsShift MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}

theorem contraction (h : C.PosSemidef) (i j : ι) (d : ℕ) :
    (∫ x : Points ι, H (C i i) d (x i) * H (C j j) d (x j) ∂dist C) =
      d.factorial * (C i j)^d := by
  induction d with
  | zero => simp [H]
  | succ d ih =>
    have dg := diffH C (row C i) j (d+1)
    have tg := ((Test.const (dist C) (row C i) ((d+1:ℕ):ℝ)).mul
      (testH C (row C i) j (d+1-1))).mul (Test.const _ _ (row C i j))
    rw [transfer h d i (testH _ _ _ _) tg dg]
    simp only [Nat.add_sub_cancel,show ∀ a b : ℝ, a * (((d+1:ℕ):ℝ)*b*row C i j) =
      (((d+1:ℕ):ℝ)*C i j) * (a*b) from fun a b => by
        change a * (_ * b * C i j) = _
        ring]
    rw [integral_const_mul,ih,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

theorem variance (h : C.PosSemidef) (a : ι → ℝ) (d : ℕ) :
    (∫ x, X C d a x ∂dist C) =
      ∑ i, ∑ j, a i * a j * (d.factorial * (C i j)^d) := by
  have t (i j) := ((testH C 0 i d).obs.mul (testH C 0 j d).obs).int.const_mul (a i * a j)
  have e (x : Points ι) : X C d a x = ∑ i, ∑ j, a i * a j *
      (H (C i i) d (x i) * H (C j j) d (x j)) := by
    rw [X,U,sq,sum_mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => t i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => t i j)]
  exact sum_congr rfl (fun j _ => by rw [integral_const_mul,contraction h])

theorem hypercontractivity (h : C.PosSemidef) (a : ι → ℝ) (p d : ℕ) :
    (∫ x, X C d a x ^ (p+1) ∂dist C) ≤
      ((2*p+1:ℝ)^d * ∫ x, X C d a x ∂dist C) ^ (p+1) := by
  induction d generalizing a with
  | zero => simp [X,U,H]
  | succ d ih =>
    let q := (2*p+1:ℝ)
    have hq : 0 < q := by unfold q; positivity
    have n (d : ℕ) (b : ι → ℝ) : 0 ≤ ∫ x, X C d b x ∂dist C :=
      integral_nonneg fun _ => sq_nonneg _
    rcases (n (d+1) a).eq_or_lt with z|z
    · have e := (integral_eq_zero_iff_of_nonneg
        (fun x => sq_nonneg (U C (d+1) a x)) (obs C (d+1) a).int).mp z.symm
      rw [← z,mul_zero,zero_pow (Nat.succ_ne_zero _)]
      apply le_of_eq
      rw [← integral_zero (Points ι) ℝ (μ := dist C)]
      apply integral_congr_ae
      filter_upwards [e] with x hx
      exact (congrArg (· ^ (p+1)) (show X C (d+1) a x = 0 from hx)).trans
        (zero_pow (Nat.succ_ne_zero _))
    refine MomentComparison.combine
      (a := q*(d+1)) (c := fun k => q^d * ∫ x, X C d (coeff C a k) x ∂dist C)
      (Z := fun k => X C d (coeff C a k)) (by positivity)
      (mul_pos (pow_pos hq _) z) (fun k => mul_nonneg (pow_nonneg hq.le _) (n _ _))
      (obs C (d+1) a) (fun x => sq_nonneg _) (fun k => obs _ _ _)
      (fun k x => sq_nonneg _) (fun k => ih _) (recursion h a d p) ?_
    rw [second h,← mul_sum,pow_succ]
    unfold q
    ring

end
end FromAxioms.WickMoments
