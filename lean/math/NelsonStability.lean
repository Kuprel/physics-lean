import math.WickMoments
import math.GreenScales

/-!
# Coupling two Wick interactions by a covariance split

For a Gaussian field with covariance C, compare it with its low part with
covariance C−B. The mixed contraction cancels one copy of the low variance.
-/
namespace Theory.WickCoupling
open WickPolynomials WickEnergy StableTilt GaussianVertex MeasureTheory ProbabilityTheory Finset
open scoped Matrix RealInnerProductSpace
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def select (e : ι → κ) : Points κ →L[ℝ] Points ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => x (e i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem marginal {S : Matrix κ κ ℝ} (hs : S.PosSemidef) (e : ι → κ) :
    MeasurePreserving (select e) (dist S) (dist (S.submatrix e e)) := by
  refine ⟨by fun_prop,?_⟩
  unfold WickPolynomials.dist
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have k (i : ι) : (fun u => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, u⟫) ∘ select e =
        fun u => u (e i) := by
      ext
      simp [PiLp.inner_apply]
      rfl
    simp_rw [k,covariance_eval_multivariateGaussian hs,
      covarianceBilin_multivariateGaussian (hs.submatrix _)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

abbrev Pair (ι : Type) := Bool × ι
def joint (C B : Matrix ι ι ℝ) : Matrix (Pair ι) (Pair ι) ℝ :=
  Matrix.of fun i j => if i.1 && j.1 then C i.2 j.2 else C i.2 j.2 - B i.2 j.2

variable {C B : Matrix ι ι ℝ}

theorem positive (h : (C-B).PosSemidef) (hb : B.PosSemidef) :
    (joint C B).PosSemidef := by
  let e : Pair ι → ι := Prod.snd
  let D := Matrix.diagonal (fun i : Pair ι => if i.1 then (1:ℝ) else 0)
  have d : Dᴴ = D := by
    ext i j
    by_cases ij : i = j
    · subst j
      simp [D]
    · simp [D,ij,Ne.symm ij]
  have eq : joint C B = (C-B).submatrix e e + Dᴴ * B.submatrix e e * D := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [d,Matrix.add_apply]
    cases i <;> cases j <;>
      simp [D,Matrix.mul_diagonal,Matrix.diagonal_mul,e,joint]
  rw [eq]
  exact (h.submatrix e).add ((hb.submatrix e).conjTranspose_mul_mul_same D)

theorem full (h : (C-B).PosSemidef) (hb : B.PosSemidef) :
    MeasurePreserving (select (Prod.mk true)) (dist (joint C B)) (dist C) := by
  exact marginal (positive h hb) (Prod.mk true)

def weights (w : ι → ℝ) (i : Pair ι) := if i.1 then w i.2 else -w i.2
omit [DecidableEq ι] in
theorem gap (C B : Matrix ι ι ℝ) (w : ι → ℝ) (x : Points (Pair ι)) :
    U (joint C B) 4 (weights w) x =
      U C 4 w (select (Prod.mk true) x) - U (C-B) 4 w (select (Prod.mk false) x) := by
  simp [U,Fintype.sum_prod_type,weights,joint,sub_eq_add_neg]
  rfl

theorem gap_variance (h : (C-B).PosSemidef) (hb : B.PosSemidef) (w : ι → ℝ) :
    (∫ x, X (joint C B) 4 (weights w) x ∂dist (joint C B)) =
      ∑ i, 24 * w i * ∑ j, w j * (C i j ^ 4 - (C i j - B i j)^4) := by
  rw [WickMoments.variance (positive h hb)]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,weights,joint,Matrix.of_apply,
    Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_true,ite_false,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  norm_num [Nat.factorial]
  ring

end
end Theory.WickCoupling

/-!
# The lower tail of a local Wick quartic

Take mass M = 2^j m. The low field costs at most O(j²) per unit area,
while the fourth chaos of the discarded part has variance O(2⁻ʲ).
The estimate works on every torus, with no relation between j and mesh.
-/
namespace Theory.WickTail
open WickPolynomials WickCoupling WickEnergy StableTilt GaussianVertex MeasureTheory
open ProbabilityTheory Finset QuarticLattice MassiveGreen GreenScales
noncomputable section
variable {n : ℕ} {m M L : ℝ} {w : Site n → ℝ}

abbrev covar (n : ℕ) (m : ℝ) := (precision n m)⁻¹

structure Local (w : Site n → ℝ) (L : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  cell : ∀ i, w i ≤ spacing n ^ 2
  area : ∑ i, w i ≤ L

def cost (L : ℝ) := 6 * 3072^2 * L

theorem mass_le (hm : 1 ≤ m) (j : ℕ) : m ≤ 2^j * m :=
  le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))

theorem floor (hm : 1 ≤ m) (hw : Local w L) (j : ℕ) (x : Points (Site n)) :
    -(cost L * j^2) ≤ U (covar n m - covar n (2^j*m)) 4 w x := by
  have hp := zero_lt_one.trans_le hm
  have e (i : Site n) : 0 ≤ green m i i - green (2^j*m) i i :=
    sub_nonneg.mpr (anti hp (mass_le hm j) _ _)
  apply le_trans (b := ∑ i, w i * -(6 * (3072*j:ℝ)^2))
  · rw [← sum_mul,mul_neg,neg_le_neg_iff]
    unfold cost
    convert mul_le_mul_of_nonneg_right hw.area (show (0:ℝ) ≤ 6 * (3072*j:ℝ)^2 by positivity)
      using 1
    ring
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw.nonneg i)
  rw [WickPolynomials.fourth]
  exact (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (e i)
    (diagonal hm i j) 2) (by norm_num : (0:ℝ) ≤ 6))).trans (lower _ _)

end
end Theory.WickTail

/-!
# Nelson's lower-tail estimate on the lattice

The interaction may occupy any region of bounded area. Summing the
negative tail gives an exponential moment uniform in lattice spacing,
torus size, region shape and mass m ≥ 1. The constant depends on the
area bound and the upper coupling, not on the diagonal covariance.
-/
namespace Theory.NelsonStability
open Finset ProbabilityTheory WickTail WickPolynomials StableTilt MeasureTheory Filter Topology Real QuarticLattice
noncomputable section

def cap (T c : ℝ) (j : ℕ) := exp (T * (1 + c*j^2))
def tail (K : ℝ) (j : ℕ) := ((2*((j^2:ℕ):ℝ)+1)^4 * (K / 2^j))^(j^2+1)

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ} {t T c : ℝ}

open QuarticGibbs
variable {n : ℕ} {m L : ℝ} {w : Site n → ℝ}

def localGrid (m : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Grid (law n m) (Site n) := ⟨EuclideanSpace.proj,w,hw⟩

theorem action (hm : 1 ≤ m) (hw : ∀ i, 0 ≤ w i) :
    (localGrid m w hw).action = U (covar n m) 4 w := by
  ext x
  apply sum_congr rfl
  intro i _
  have e := variance_eval_multivariateGaussian (μ := 0)
    (positive n (zero_lt_one.trans_le hm)).inv.posSemidef i
  change w i * GaussianVertex.wick Var[proj i; law n m] (x i) = _
  rw [show Var[proj i; law n m] = covar n m i i from e,WickPolynomials.fourth]

end
end Theory.NelsonStability
