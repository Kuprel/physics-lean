import FromAxioms.WickPolynomials

/-!
# Moment recursion for a homogeneous Gaussian polynomial

A factor of the covariance converts the directional derivatives into
squares, even if the Gaussian law is singular.
-/
namespace FromAxioms.WickEnergy
open WickPolynomials StableTilt GibbsShift MeasureTheory ProbabilityTheory Finset
open scoped MatrixOrder Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}

theorem integration (h : C.PosSemidef) (d : ℕ) (a : ι → ℝ)
    {f : Points ι → ℝ} {g : ι → Points ι → ℝ}
    (tf : ∀ i, Test (dist C) (row C i) f) (tg : ∀ i, Test (dist C) (row C i) (g i))
    (df : ∀ i, Along (row C i) f (g i)) :
    (∫ x, U C (d+1) a x * f x ∂dist C) =
      ∫ x, ∑ i, a i * (H (C i i) d (x i) * g i x) ∂dist C := by
  simp only [U,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
      (((testH C (row C i) i _).obs.mul (tf i).obs).int.const_mul (a i))),
    integral_finsetSum _ (fun i _ =>
      (((testH C (row C i) i _).obs.mul (tg i).obs).int.const_mul (a i)))]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_const_mul,transfer h _ _ (tf i) (tg i) (df i)]

def coeff (C : Matrix ι ι ℝ) (a : ι → ℝ) (k i : ι) := a i * CFC.sqrt C k i

theorem gram (h : C.PosSemidef) (a : ι → ℝ) (d : ℕ) (x : Points ι) :
    (∑ i, a i * H (C i i) d (x i) * U C d (fun j => a j * row C i j) x) =
      ∑ k, U C d (coeff C a k) x ^ 2 := by
  have factor : (CFC.sqrt C)ᴴ * CFC.sqrt C = C := by
    rw [show (CFC.sqrt C)ᴴ = CFC.sqrt C from
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian,
      CFC.sqrt_mul_sqrt_self C h.nonneg]
  have e (i j : ι) : row C i j = ∑ k, CFC.sqrt C k i * CFC.sqrt C k j := by
    change C i j = _
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
      using congrArg (fun B => B i j) factor.symm
  simp only [U,coeff,sq,mul_sum,e,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => by ring))


def X (C : Matrix ι ι ℝ) (d : ℕ) (a : ι → ℝ) (x : Points ι) := U C d a x ^ 2

theorem obs (C : Matrix ι ι ℝ) (d : ℕ) (a : ι → ℝ) : Observable (dist C) (X C d a) :=
  (testU C 0 d a).obs.pow 2

/-- In degree d+1 the coefficient 2p+1 comes entirely from the derivative
of the remaining 2p+1 factors. -/
theorem recursion (h : C.PosSemidef) (a : ι → ℝ) (d p : ℕ) :
    (∫ x, X C (d+1) a x ^ (p+1) ∂dist C) =
      ((2*p+1:ℝ)*(d+1:ℝ)) * ∑ k, ∫ x, X C (d+1) a x ^ p * X C d (coeff C a k) x ∂dist C := by
  let u := U C (d+1) a
  let b := (2*p+1:ℝ)*(d+1:ℝ)
  let f := fun x => u x ^ (2*p+1)
  let g := fun i x => b * X C (d+1) a x ^ p * U C d (fun j => a j * row C i j) x
  have tf (i : ι) : Test (dist C) (row C i) f := (testU _ _ _ _).pow _
  have tg (i : ι) : Test (dist C) (row C i) (g i) :=
    ((Test.const _ _ b).mul (((testU _ _ _ _).pow 2).pow p)).mul (testU _ _ _ _)
  have df (i : ι) : Along (row C i) f (g i) := by
    intro x s
    convert (diffU C (row C i) d a x s).fun_pow (2*p+1) using 1 <;> try rfl
    simp only [g,b,X,← pow_mul,Nat.add_sub_cancel]
    push_cast
    ring
  have l (x : Points ι) : X C (d+1) a x ^ (p+1) = U C (d+1) a x * f x := by
    unfold X f u
    rw [← pow_mul,show 2*(p+1)=2*p+1+1 by omega,pow_succ']
  have r (x : Points ι) : (∑ i, a i * (H (C i i) d (x i) * g i x)) =
      b * ∑ k, X C (d+1) a x ^ p * X C d (coeff C a k) x := by
    rw [← mul_sum]
    unfold X
    rw [← gram h]
    simp only [mul_sum,g,X]
    exact sum_congr rfl (fun i _ => by ring)
  simp_rw [l]
  rw [integration h d a tf tg df]
  simp_rw [r]
  rw [integral_const_mul,integral_finsetSum _ (fun k _ =>
    (((obs C (d+1) a).pow p).mul (obs C d (coeff C a k))).int)]

theorem second (h : C.PosSemidef) (a : ι → ℝ) (d : ℕ) :
    (∫ x, X C (d+1) a x ∂dist C) =
      (d+1:ℝ) * ∑ k, ∫ x, X C d (coeff C a k) x ∂dist C := by
  simpa using recursion h a d 0


end
end FromAxioms.WickEnergy
