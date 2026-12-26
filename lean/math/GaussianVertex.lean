import Mathlib
import math.Irreducible

/-!
# A single Wick vertex tested against Gaussian linear observables

Start with an actual centered Gaussian law. Polarization of its moments
through order eight computes the insertion of a normal-ordered fourth
power, including all counterterms. The covariance can be singular.
-/
namespace Theory.GaussianVertex
open ProbabilityTheory MeasureTheory Real
open scoped NNReal
noncomputable section

private theorem step (v : ℝ) (n : ℕ) :
    let g := fun x : ℝ => exp (v * x^2/2)
    iteratedDeriv (n+2) g 0 = (n+1:ℝ) * v * iteratedDeriv n g 0 := by
  intro g
  have hg : ContDiffAt ℝ (↑(n+1)) g 0 := by unfold g; fun_prop
  have h : deriv g = fun x => v * ((id : ℝ → ℝ) * g) x := by
    ext x
    have d := (((hasDerivAt_id' x).pow 2).const_mul v).div_const 2
    rw [show deriv g x = _ from d.exp.deriv]
    simp [g]
    ring
  rw [iteratedDeriv_succ',h,iteratedDeriv_const_mul (f := ((id : ℝ → ℝ) * g)) v (contDiffAt_id.mul hg),
    iteratedDeriv_mul contDiffAt_id hg, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id]
    ring
  · intro i _ hi
    simp [iteratedDeriv_id,hi]
  · intro ha
    simp at ha

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

def Centered (μ : Measure E) : Prop := ∀ X : StrongDual ℝ E, (∫ x, X x ∂μ) = 0

variable (h : Centered μ) (X Y : StrongDual ℝ E)

include h in
theorem moments :
    (∫ x, X x ^ 2 ∂μ) = Var[X; μ] ∧
    (∫ x, X x ^ 4 ∂μ) = 3 * Var[X; μ] ^ 2 ∧
    (∫ x, X x ^ 6 ∂μ) = 15 * Var[X; μ] ^ 3 ∧
    (∫ x, X x ^ 8 ∂μ) = 105 * Var[X; μ] ^ 4 := by
  let v := Var[X; μ]
  let g := fun x : ℝ => exp (v * x^2/2)
  have p (n : ℕ) : (∫ x, X x ^ n ∂μ) = iteratedDeriv n g 0 := by
    have he : μ.map X = gaussianReal 0 v.toNNReal := by
      rw [IsGaussian.map_eq_gaussianReal, h X]
    rw [← integral_map X.measurable.aemeasurable (f := fun x : ℝ => x^n) (by fun_prop),he]
    change (∫ x, (id ^ n : ℝ → ℝ) x ∂gaussianReal 0 v.toNNReal) = _
    rw [← iteratedDeriv_mgf_zero (by simp),mgf_id_gaussianReal]
    simp only [Real.coe_toNNReal v (variance_nonneg X μ),zero_mul,zero_add]
    rfl
  have base : iteratedDeriv 0 g 0 = 1 := by simp [g]
  rw [p,p,p,p,step v 6,step v 4,step v 2,step v 0,base]
  unfold v
  norm_num
  constructor
  · ring
  constructor
  · ring
  ring

theorem power (μ : Measure E) [IsGaussian μ] (n : ℕ) :
    Integrable (fun x => (X x)^n) μ := by
  by_cases hn : n = 0
  · simp [hn]
  exact ((IsGaussian.memLp_dual μ X n (by simp)).integrable_norm_pow hn).mono'
    (by fun_prop) (by filter_upwards with x; rw [norm_pow])

theorem product (μ : Measure E) [IsGaussian μ] (n m : ℕ) :
    Integrable (fun x => X x^n * Y x^m) μ := by
  have a (Z : StrongDual ℝ E) (k : ℕ) : MemLp (fun x => Z x^k) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simp_rw [← pow_mul]; exact power Z μ _)
  exact (a X n).integrable_mul (a Y m)

open Polynomial in
/-- Read a mixed moment off the law of all linear combinations. -/
theorem extract (n k : ℕ) (hk : k ≤ n) (p : ℝ[X])
    (hp : ∀ t : ℝ, (∫ x, (X x + t * Y x)^n ∂μ) = p.eval t) :
    ↑(n.choose k) * (∫ x, X x^(n-k) * Y x^k ∂μ) = p.coeff k := by
  let a := fun i => ↑(n.choose i) * (∫ x, X x^(n-i) * Y x^i ∂μ)
  have e : p = ∑ i ∈ Finset.range (n+1), monomial i (a i) := by
    refine Polynomial.funext fun t => ?_
    rw [← hp,eval_finsetSum]
    have f (x : E) : (X x + t * Y x)^n = ∑ i ∈ Finset.range (n+1),
        (↑(n.choose i) * t^i) * (X x^(n-i) * Y x^i) := by
      rw [add_comm,add_pow]
      apply Finset.sum_congr rfl
      intros
      ring
    simp_rw [f]
    rw [integral_finsetSum _ (fun i _ => (product X Y μ (n-i) i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,eval_monomial]
    unfold a
    ring
  rw [e,finsetSum_coeff]
  simp [Polynomial.coeff_monomial_apply,Nat.lt_succ_iff.2 hk,a,-Polynomial.coeff_monomial]

theorem combine (μ : Measure E) [IsGaussian μ] (t : ℝ) :
    Var[⇑(X + t • Y); μ] = Var[X; μ] + 2 * (t * cov[X,Y; μ]) + t^2 * Var[Y; μ] := by
  change Var[⇑X + t • ⇑Y; μ] = _
  rw [variance_add (IsGaussian.memLp_dual μ X 2 (by simp))
    ((IsGaussian.memLp_dual μ Y 2 (by simp)).const_smul t),covariance_smul_right,variance_smul]

open Polynomial in
include h in
theorem two_two :
    (∫ x, X x^2 * Y x^2 ∂μ) = Var[X; μ]*Var[Y; μ] + 2*cov[X,Y; μ] ^ 2 := by
  let a := Var[X; μ]
  let b := cov[X,Y; μ]
  let c := Var[Y; μ]
  have e := extract (μ := μ) X Y 4 2 (by decide)
    (C (3 : ℝ) * (C (a^2) * Polynomial.X^0 +
      C (4*a*b) * Polynomial.X^1 +
      C (2*a*c+4*b^2) * Polynomial.X^2 +
      C (4*b*c) * Polynomial.X^3 +
      C (c^2) * Polynomial.X^4))
    (fun t => by
      have r := (moments h (X + t • Y)).2.1
      rw [combine X Y μ] at r
      change (∫ x, (X x + t * Y x)^4 ∂μ) = _ at r
      rw [r]
      simp [a,b,c]
      ring)
  simp only [coeff_C_mul,coeff_add,coeff_X_pow] at e
  norm_num [a,b,c,Nat.choose] at e
  linarith only [e]

open Polynomial in
include h in
theorem two_four :
    (∫ x, X x^2 * Y x^4 ∂μ) = 3*Var[X; μ]*Var[Y; μ] ^ 2 + 12*cov[X,Y; μ] ^ 2 * Var[Y; μ] := by
  let a := Var[X; μ]
  let b := cov[X,Y; μ]
  let c := Var[Y; μ]
  have e := extract (μ := μ) X Y 6 4 (by decide)
    (C (15 : ℝ) * (C (a^3) * Polynomial.X^0 +
      C (6*a^2*b) * Polynomial.X^1 +
      C (3*a^2*c+12*a*b^2) * Polynomial.X^2 +
      C (12*a*b*c+8*b^3) * Polynomial.X^3 +
      C (3*a*c^2+12*b^2*c) * Polynomial.X^4 +
      C (6*b*c^2) * Polynomial.X^5 +
      C (c^3) * Polynomial.X^6))
    (fun t => by
      have r := (moments h (X + t • Y)).2.2.1
      rw [combine X Y μ] at r
      change (∫ x, (X x + t * Y x)^6 ∂μ) = _ at r
      rw [r]
      simp [a,b,c]
      ring)
  simp only [coeff_C_mul,coeff_add,coeff_X_pow] at e
  norm_num [a,b,c,Nat.choose] at e
  linarith only [e]

open Polynomial in
include h in
theorem four_four :
    (∫ x, X x^4 * Y x^4 ∂μ) = 9*Var[X; μ] ^ 2 * Var[Y; μ] ^ 2 +
      72*cov[X,Y; μ] ^ 2 * Var[X; μ]*Var[Y; μ] + 24*cov[X,Y; μ] ^ 4 := by
  let a := Var[X; μ]
  let b := cov[X,Y; μ]
  let c := Var[Y; μ]
  have e := extract (μ := μ) X Y 8 4 (by decide)
    (C (105 : ℝ) * (C (a^4) * Polynomial.X^0 +
      C (8*a^3*b) * Polynomial.X^1 +
      C (4*a^3*c+24*a^2*b^2) * Polynomial.X^2 +
      C (24*a^2*b*c+32*a*b^3) * Polynomial.X^3 +
      C (6*a^2*c^2+48*a*b^2*c+16*b^4) * Polynomial.X^4 +
      C (24*a*b*c^2+32*b^3*c) * Polynomial.X^5 +
      C (4*a*c^3+24*b^2*c^2) * Polynomial.X^6 +
      C (8*b*c^3) * Polynomial.X^7 +
      C (c^4) * Polynomial.X^8))
    (fun t => by
      have r := (moments h (X + t • Y)).2.2.2
      rw [combine X Y μ] at r
      change (∫ x, (X x + t * Y x)^8 ∂μ) = _ at r
      rw [r]
      simp [a,b,c]
      ring)
  simp only [coeff_C_mul,coeff_add,coeff_X_pow] at e
  norm_num [a,b,c,Nat.choose] at e
  linarith only [e]

/-- Normal ordering uses the variance of the free field at this very site. -/
def wick (c y : ℝ) := y^4 - 6*c*y^2 + 3*c^2

theorem lower (c y : ℝ) : -(6*c^2) ≤ wick c y := by
  unfold wick
  nlinarith [sq_nonneg (y^2-3*c)]

variable (μ) in
theorem integrable (n : ℕ) :
    Integrable (fun x => X x^n * wick Var[Y; μ] (Y x)) μ := by
  have a := ((product X Y μ n 4).sub ((product X Y μ n 2).const_mul
    (6 * Var[Y; μ]))).add ((power X μ n).const_mul (3 * Var[Y; μ] ^ 2))
  exact a.congr (by filter_upwards with x; simp only [Pi.add_apply,Pi.sub_apply,wick]; ring)

private theorem expand (μ : Measure E) [IsGaussian μ] (n : ℕ) :
    (∫ x, X x^n * wick Var[Y; μ] (Y x) ∂μ) =
    (∫ x, X x^n * Y x^4 ∂μ) - 6*Var[Y; μ] * (∫ x, X x^n * Y x^2 ∂μ) +
      3*Var[Y; μ] ^ 2 * (∫ x, X x^n ∂μ) := by
  have e (x : E) : X x^n * wick Var[Y; μ] (Y x) =
      X x^n * Y x^4 - 6*Var[Y; μ] * (X x^n * Y x^2) +
        3*Var[Y; μ] ^ 2 * X x^n := by unfold wick; ring
  simp_rw [e]
  have a := (product X Y μ n 2).const_mul (6 * Var[Y; μ])
  rw [integral_add ((product X Y μ n 4).sub' a) ((power X μ n).const_mul _),
    integral_sub (product X Y μ n 4) a,integral_const_mul,integral_const_mul]

include h in
theorem insertion :
    (∫ x, X x^0 * wick Var[Y; μ] (Y x) ∂μ) = 0 ∧
    (∫ x, X x^2 * wick Var[Y; μ] (Y x) ∂μ) = 0 ∧
    (∫ x, X x^4 * wick Var[Y; μ] (Y x) ∂μ) = 24 * cov[X,Y; μ] ^ 4 := by
  have hxy : (∫ x, X x^4 * Y x^2 ∂μ) =
      3*Var[Y; μ]*Var[X; μ] ^ 2 + 12*cov[X,Y; μ] ^ 2 * Var[X; μ] := by
    rw [covariance_comm]
    simpa only [mul_comm] using two_four h Y X
  rw [expand,expand,expand]
  simp only [pow_zero,one_mul,integral_const,probReal_univ,one_smul,
    (moments h Y).1,(moments h Y).2.1,(moments h X).1,(moments h X).2.1,
    hxy,two_two h X Y,two_four h X Y,four_four h X Y]
  exact ⟨by ring,by ring,by ring⟩

end
end Theory.GaussianVertex
