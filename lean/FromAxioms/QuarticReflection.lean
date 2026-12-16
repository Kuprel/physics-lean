import FromAxioms.GaussianInteriors
import FromAxioms.TorusReflection

/-!
# Reflection positivity of the interacting square lattice

Use the rows of the massive lattice operator as Gaussian coordinates
in each open half. These two interior vectors and the field on the
reflection planes are independent under the free measure. The
Dirichlet problem recovers the field in each half. The local Gibbs
factor then splits into two identical weights, with half of the
boundary action assigned to each.
-/
namespace FromAxioms.QuarticReflection
open ProbabilityTheory MeasureTheory Matrix QuarticLattice TorusReflection
open GaussianInteriors StableTilt
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ} {m : ℝ}

def source (m : ℝ) (i : Site n) : StrongDual ℝ (Space n) :=
  probe n m (Pi.single i 1)

theorem row (i : Site n) (x : Space n) :
    source m i x = ∑ j, precision n m i j * x j := by
  rw [source,probe,Matrix.single_one_vecMul,_root_.sum_apply]
  rfl

theorem cross (hm : 0 < m) (i j : Site n) :
    cov[source m i,source m j; law n m] = precision n m i j := by
  have e : ⇑(source m i) = fun x => ∑ k, precision n m i k * (grid n m).field k x :=
    funext (row _)
  rw [e,covariance_fun_sum_left
    (X := fun k x => precision n m i k * (grid n m).field k x)
    (fun k => (IsGaussian.memLp_dual (law n m) ((grid n m).field k) 2
      (by simp)).const_mul _) (IsGaussian.memLp_dual _ _ _ (by simp))]
  have a (k) : cov[(grid n m).field k,source m j; law n m] = (Pi.single j 1 : Site n → ℝ) k :=
    (covariance_comm _ _).trans (propagator hm (Pi.single j 1) k)
  simp_rw [covariance_const_mul_left,a]
  simp [Pi.single_apply]

def right (m : ℝ) (i : Half n) := source m i.val
def left (m : ℝ) (i : Half n) := source m (other i)
def edge (j : Wall n) : StrongDual ℝ (Space n) := EuclideanSpace.proj j.val

/-- Solve for the field given the boundary and the interior source. -/
def solve (m : ℝ) (b : Wall n → ℝ) (z : Half n → ℝ) : Half n → ℝ :=
  let p := fun i : Half n => i.val
  let A := (precision n m).submatrix p p
  A⁻¹ *ᵥ (z - fun i => ∑ j : Wall n, precision n m i.val j.val * b j)

theorem recover (hm : 0 < m) (h : Even ((n+1)*(n+1))) (x : Space n) :
    solve m (bundle edge x) (bundle (right m) x) = (fun i => x i.val) ∧
    solve m (bundle edge x) (bundle (left m) x) = (fun i => x (other i)) := by
  let p := fun i : Half n => i.val
  let A := (precision n m).submatrix p p
  have pd : A.PosDef := (QuarticLattice.positive n hm).submatrix Subtype.val_injective
  have invert (v : Half n → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),one_mulVec]
  have a (i j : Half n) : precision n m (other i) j.val = 0 := by
    rw [other,← isometry,twice]
    exact separated _ h i j
  have b (i : Half n) (j : Wall n) :
      precision n m (other i) j.val = precision n m i.val j.val := by
    simpa only [j.property,other] using isometry m i.val j.val
  have c (i j : Half n) :
      precision n m (other i) (other j) = precision n m i.val j.val := isometry _ _ _
  constructor
  · refine Eq.trans (congrArg (fun v => A⁻¹ *ᵥ v) ?_) (invert _)
    ext1 i
    change source m i.val x - (∑ j : Wall n, precision n m i.val j.val * x j.val) =
      ∑ j : Half n, precision n m i.val j.val * x j.val
    rw [row,TorusReflection.partition]
    simp [separated _ h]
  · refine Eq.trans (congrArg (fun v => A⁻¹ *ᵥ v) ?_) (invert _)
    ext1 i
    change source m (other i) x - (∑ j : Wall n, precision n m i.val j.val * x j.val) =
      ∑ j : Half n, precision n m i.val j.val * x (other j)
    rw [row,TorusReflection.partition]
    simp [a,b,c]

def potential (m : ℝ) (i : Site n) (v : ℝ) :=
  spacing n ^ 2 * GaussianVertex.wick ((precision n m)⁻¹ i i) v

def halfAction (m : ℝ) (b : Wall n → ℝ) (v : Half n → ℝ) :=
  (∑ i : Half n, potential m i.val (v i)) +
    (∑ i : Wall n, potential m i.val (b i))/2

def plus (x : Space n) (i : Half n) := x i.val
def minus (x : Space n) (i : Half n) := x (other i)
def wall (x : Space n) (j : Wall n) := x j.val

theorem factor (hm : 0 < m) (x : Space n) :
    (grid n m).action x =
      halfAction m (wall x) (plus x) + halfAction m (wall x) (minus x) := by
  have v (i : Site n) : Var[(grid n m).field i; law n m] = (precision n m)⁻¹ i i :=
    variance_eval_multivariateGaussian (QuarticLattice.positive n hm).inv.posSemidef i
  have e (i : Site n) : (grid n m).w i * (grid n m).vertex i x = potential m i (x i) := by
    rw [QuarticGibbs.Grid.vertex,v]
    rfl
  have a (i : Half n) : potential m (other i) (x (other i)) =
      potential m i.val (minus x i) := by
    unfold potential minus other
    rw [mirror hm]
  unfold QuarticGibbs.Grid.action halfAction
  simp_rw [e]
  rw [TorusReflection.partition]
  simp_rw [a]
  unfold plus wall
  ring

abbrev Test (n : ℕ) := (Wall n → ℝ) × (Half n → ℝ) → ℂ

def insertion (F : Test n) (x : Space n) : ℂ :=
  conj (F (wall x,plus x)) * F (wall x,minus x)

def damp (m t : ℝ) (F : Test n) (b : Wall n → ℝ) (z : Half n → ℝ) : ℂ :=
  F (b,solve m b z) * (Real.exp (-t * halfAction m b (solve m b z)) : ℂ)

theorem measurable (m t : ℝ) (F : Test n) (hf : Measurable F) :
    Measurable (Function.uncurry (damp m t F)) := by
  have c : Continuous (Function.uncurry (@solve n m)) := by
    unfold Function.uncurry solve
    apply Continuous.matrix_mulVec continuous_const
    fun_prop
  have a : Continuous (Function.uncurry (@halfAction n m)) := by
    unfold Function.uncurry halfAction potential GaussianVertex.wick
    fun_prop
  exact (hf.comp (continuous_fst.prodMk c).measurable).mul
    (Complex.continuous_ofReal.comp
      ((continuous_const.mul (a.comp (continuous_fst.prodMk c))).rexp)).measurable

theorem product (hm : 0 < m) (h : Even ((n+1)*(n+1))) (t : ℝ) (F : Test n) (x : Space n) :
    conj (damp m t F (bundle edge x) (bundle (right m) x)) *
        damp m t F (bundle edge x) (bundle (left m) x) =
      insertion F x * (Real.exp (-t * (grid n m).action x) : ℂ) := by
  obtain ⟨p,q⟩ := recover hm h x
  change _ = plus x at p
  change _ = minus x at q
  unfold damp
  rw [p,q,map_mul,Complex.conj_ofReal,factor hm,mul_add (-t),Real.exp_add,Complex.ofReal_mul]
  change _ * _ * (_ * _) = (conj (F (bundle edge x,plus x)) * F (bundle edge x,minus x)) *
    ((Real.exp (-t * halfAction m (bundle edge x) (plus x)) : ℂ) *
      (Real.exp (-t * halfAction m (bundle edge x) (minus x)) : ℂ))
  ring

/-- The normalized interacting reflection form. -/
def form (m t : ℝ) (F : Test n) :=
  (∫ x, insertion F x * (Real.exp (-t * (grid n m).action x) : ℂ) ∂law n m).re /
    raw (law n m) (grid n m).action (fun _ => 1) t

theorem reflection (hm : 0 < m) (h : Even ((n+1)*(n+1))) {t : ℝ} (ht : 0 ≤ t)
    (F : Test n) (hf : Measurable F) (hi : Integrable (insertion F) (law n m)) :
    0 ≤ form m t F := by
  have a (i j : Half n) : cov[right m i,right m j; law n m] =
      cov[left m i,left m j; law n m] := by
    rw [right,right,left,left,cross hm,cross hm]
    exact (isometry m i.val j.val).symm
  have b (i j : Half n) : cov[right m i,left m j; law n m] = 0 := by
    rw [right,left,cross hm,separated m h]
  have c (i : Site n) (j : Wall n) (ne : j.val ≠ i) :
      cov[source m i,edge j; law n m] = 0 := by
    have v := propagator hm (Pi.single i 1) j.val
    rw [Pi.single_eq_of_ne ne] at v
    exact v
  have e (i : Half n) (j : Wall n) : j.val ≠ other i := by
    intro he
    have r := congrArg (flip n) he
    rw [j.property,other,twice] at r
    exact apart i j r.symm
  have u := (grid n m).stable
  obtain ⟨B,_,hB⟩ := u.bound
  have k : Integrable (fun x => insertion F x *
      (Real.exp (-t * (grid n m).action x) : ℂ)) (law n m) := by
    refine hi.mul_bdd (c := Real.exp (t*B)) ?_ ?_
    · have hc := u.cont
      fun_prop
    filter_upwards with x
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (hB x) ht]
  simp_rw [← product hm h] at k
  have z := GaussianInteriors.positive (centered n m) (right m) (left m) edge
    a b (fun i j => c _ j (apart i j).symm) (fun i j => c _ j (e i j))
    (damp m t F) (measurable m t F hf) k
  simp_rw [product hm h] at z
  exact div_nonneg z (u.partition ht).le

end
end FromAxioms.QuarticReflection
