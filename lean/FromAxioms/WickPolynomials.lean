import FromAxioms.GibbsShift

/-!
# Wick polynomials for correlated Gaussian coordinates

Every homogeneous sum has a directional derivative of one lower degree.
Integration by parts cancels the diagonal contraction before the moment
estimate is applied.
-/
namespace FromAxioms.WickPolynomials
open StableTilt GibbsShift GaussianVertex MeasureTheory ProbabilityTheory Finset
noncomputable section

def H (c : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | k+2, z => z * H c (k+1) z - ((k:ℝ)+1)*c * H c k z

theorem step (c : ℝ) (d : ℕ) (z : ℝ) :
    H c (d+1) z = z * H c d z - d*c * H c (d-1) z := by
  cases d <;> simp [H]

@[simp] theorem fourth (c z : ℝ) : H c 4 z = wick c z := by
  norm_num [H,wick]
  ring

theorem derivative (c : ℝ) (d : ℕ) (z : ℝ) :
    HasDerivAt (H c d) (d * H c (d-1) z) z := by
  induction d using Nat.twoStepInduction with
  | zero => simpa [H] using (hasDerivAt_const z (1:ℝ))
  | one => simpa [H] using hasDerivAt_id' z
  | more k hk hk' =>
    have h := ((hasDerivAt_id' z).fun_mul hk').fun_sub (hk.const_mul ((k+1:ℝ)*c))
    convert h using 1 <;> try rfl
    · rw [show k+2-1=k+1 by omega,show k+1-1=k by omega,step c k z]
      push_cast
      ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Points (ι : Type) := EuclideanSpace ℝ ι
abbrev dist (C : Matrix ι ι ℝ) := multivariateGaussian 0 C
abbrev proj (i : ι) : StrongDual ℝ (Points ι) := EuclideanSpace.proj i
def row (C : Matrix ι ι ℝ) (i : ι) : Points ι := WithLp.toLp 2 (C i)
def U (C : Matrix ι ι ℝ) (d : ℕ) (a : ι → ℝ) (x : Points ι) :=
  ∑ i, a i * H (C i i) d (x i)

theorem centered (C : Matrix ι ι ℝ) : Centered (dist C) := by
  intro X
  have e := X.integral_comp_comm (IsGaussian.integrable_id (μ := dist C))
  simpa [id_def,dist,integral_id_multivariateGaussian] using e

theorem pairing {C : Matrix ι ι ℝ} (h : C.PosSemidef) (i : ι)
    (Y : StrongDual ℝ (Points ι)) : Y (row C i) = cov[proj i,Y; dist C] := by
  let b := EuclideanSpace.basisFun ι ℝ
  let a := fun j => Y (b j)
  have e (x : Points ι) : Y x = ∑ j, a j * proj j x := by
    conv_lhs => rw [← b.sum_repr x,map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [e,show ⇑Y = _ from funext e,covariance_fun_sum_right
    (X := fun j x => a j * proj j x)
    (fun j => (IsGaussian.memLp_dual _ (proj j) 2 (by simp)).const_mul _)
    (IsGaussian.memLp_dual _ _ _ (by simp))]
  simp_rw [covariance_const_mul_right]
  exact sum_congr rfl (fun j _ => congrArg (a j * ·)
    (covariance_eval_multivariateGaussian h i j).symm)

variable (C : Matrix ι ι ℝ) (v : Points ι)

theorem testH (i : ι) (d : ℕ) :
    Test (dist C) v (fun x => H (C i i) d (x i)) := by
  induction d using Nat.twoStepInduction with
  | zero => simpa [H] using Test.const (dist C) v 1
  | one => exact Test.linear _ _ (proj i)
  | more k hk hk' =>
    simp only [H]
    exact ((Test.linear (dist C) v (proj i)).mul hk').sub ((Test.const _ _ _).mul hk)

theorem testU (d : ℕ) (a : ι → ℝ) : Test (dist C) v (U C d a) :=
  Test.sum (fun i => (Test.const _ _ (a i)).mul (testH C v i d))

omit [DecidableEq ι] in
theorem diffH (i : ι) (d : ℕ) :
    Along v (fun x => H (C i i) d (x i))
      (fun x => d * H (C i i) (d-1) (x i) * v i) := by
  intro x s
  exact (derivative _ _ _).comp s (direction (proj i) v x s)

omit [DecidableEq ι] in
theorem diffU (d : ℕ) (a : ι → ℝ) :
    Along v (U C (d+1) a) (fun x => (d+1:ℝ) * U C d (fun j => a j * v j) x) := by
  intro x s
  simp only [U,mul_sum]
  refine HasDerivAt.fun_sum (A := fun i (r : ℝ) => a i * H (C i i) (d+1)
    ((x+r • v) i)) (fun i _ => ?_)
  convert (diffH C v i (d+1) x s).const_mul (a i) using 1 <;> try rfl
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring


variable {C} {f g : Points ι → ℝ}

theorem transfer (h : C.PosSemidef) (d : ℕ) (i : ι)
    (tf : Test (dist C) (row C i) f) (tg : Test (dist C) (row C i) g)
    (df : Along (row C i) f g) :
    (∫ x, H (C i i) (d+1) (x i) * f x ∂dist C) =
      ∫ x, H (C i i) d (x i) * g x ∂dist C := by
  let w := row C i
  let A := fun x : Points ι => H (C i i) d (x i)
  let B := fun x : Points ι => d * H (C i i) (d-1) (x i) * w i
  have ta : Test (dist C) w A := testH _ _ _ _
  have tb : Test (dist C) w B :=
    ((Test.const _ _ _).mul (testH _ _ _ _)).mul (Test.const _ _ _)
  have du : Along w (fun x => A x * f x) (fun x => B x * f x + A x * g x) :=
    fun x s => (diffH C w i d x s).fun_mul (df x s)
  have t := ta.mul tf
  have u := (tb.mul tf).add (ta.mul tg)
  obtain ⟨b,ob,hb⟩ := u.bound
  have e := GaussianDisplacement.parts (centered C) (proj i) w (pairing h i)
    t.obs.cont (t.obs.lp 2 (by simp)) u.obs.cont du ob.int hb
  rw [integral_add (tb.obs.mul tf.obs).int (ta.obs.mul tg.obs).int] at e
  have r (x : Points ι) : H (C i i) (d+1) (x i) * f x =
      proj i x * (A x * f x) - B x * f x := by
    rw [step]
    change (_ - _) * _ = x i * (H _ _ _ * _) - d * H (C i i) (d-1) (x i) * C i i * f x
    ring
  simp_rw [r]
  rw [integral_sub ((Test.linear (dist C) w (proj i)).obs.mul t.obs).int
    (tb.obs.mul tf.obs).int,e,add_sub_cancel_left]


end
end FromAxioms.WickPolynomials
