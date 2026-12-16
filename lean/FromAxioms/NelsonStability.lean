import FromAxioms.WickMoments
import FromAxioms.GreenScales

/-!
# Coupling two Wick interactions by a covariance split

For a Gaussian field with covariance C, compare it with its low part with
covariance C−B. The mixed contraction cancels one copy of the low variance.
-/
namespace FromAxioms.WickCoupling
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
end FromAxioms.WickCoupling

/-!
# The lower tail of a local Wick quartic

Take mass M = 2^j m. The low field costs at most O(j²) per unit area,
while the fourth chaos of the discarded part has variance O(2⁻ʲ).
The estimate works on every torus, with no relation between j and mesh.
-/
namespace FromAxioms.WickTail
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
def rate (L : ℝ) := 24 * L * errorConstant

theorem mass_le (hm : 1 ≤ m) (j : ℕ) : m ≤ 2^j * m :=
  le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))

theorem row_error (hm : 1 ≤ m) (le : m ≤ M) (hw : Local w L) (i : Site n) :
    M * (∑ k, w k * (covar n m i k ^ 4 - (covar n m i k - covar n M i k)^4)) ≤
      errorConstant := by
  have hp := zero_lt_one.trans_le hm
  have p := hp.trans_le le
  have e (k : Site n) : 0 ≤ (green m i k)^4 - (green m i k - green M i k)^4 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (anti hp le i k))
      (sub_le_self _ (MassiveGreen.nonneg p i k)) _)
  apply le_trans _ (error hm le i)
  rw [mul_assoc M,Finset.mul_sum (a := spacing n^2)]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply sum_le_sum
  intro k _
  change w k * (green m k i ^ 4 - (green m k i - green M k i)^4) ≤ _
  rw [symmetric hp i k,symmetric p i k]
  exact mul_le_mul_of_nonneg_right (hw.cell k) (e k)

theorem variance (hm : 1 ≤ m) (hw : Local w L) (j : ℕ) :
    let S := joint (covar n m) (covar n (2^j*m))
    (∫ x, X S 4 (weights w) x ∂dist S) ≤ rate L / 2^j := by
  let M := 2^j*m
  have hp := zero_lt_one.trans_le hm
  have le : m ≤ M := mass_le hm j
  have a := positive_difference n hp le
  have b := (QuarticLattice.positive n (hp.trans_le le)).inv.posSemidef
  dsimp only
  rw [gap_variance a b,le_div_iff₀ (by positivity),mul_comm,Finset.mul_sum]
  refine le_trans (b := ∑ i, 24 * w i * errorConstant) (sum_le_sum fun i _ => ?_) ?_
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (hw.nonneg i))
    refine le_trans ?_ (row_error hm le hw i)
    apply mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm)
    apply sum_nonneg
    intro k _
    apply mul_nonneg (hw.nonneg k)
    change 0 ≤ (green m k i)^4 - (green m k i - green M k i)^4
    exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (anti hp le k i))
      (sub_le_self _ (MassiveGreen.nonneg (hp.trans_le le) k i)) _)
  · rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.area (by norm_num))
      (by unfold errorConstant GreenPowers.level; positivity)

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


/-- The tail is controlled by a free-field estimate. The exponent p+1
is at our disposal and does not occur in the threshold. -/
theorem probability (hm : 1 ≤ m) (hw : Local w L) (j p : ℕ) :
    (law n m).real {x | U (covar n m) 4 w x ≤ -(1 + cost L * j^2)} ≤
      ((2*p+1:ℝ)^4 * (rate L / 2^j))^(p+1) := by
  let S := joint (covar n m) (covar n (2^j*m))
  let F := X S 4 (weights w)
  have hp := zero_lt_one.trans_le hm
  have a := positive_difference n hp (mass_le hm j)
  have b := (QuarticLattice.positive n (hp.trans_le (mass_le hm j))).inv.posSemidef
  have hs : S.PosSemidef := WickCoupling.positive a b
  have mu : MeasurePreserving (select (Prod.mk true)) (dist S) (law n m) :=
    WickCoupling.full a b
  have t : MeasurableSet {x | U (covar n m) 4 w x ≤ -(1 + cost L * j^2)} :=
    measurableSet_le (testU _ 0 4 w).obs.cont.measurable measurable_const
  rw [measureReal_def,← mu.measure_preimage t.nullMeasurableSet,← measureReal_def]
  have i : Integrable (fun x => F x ^ (p+1)) (dist S) := ((obs _ _ _).pow _).int
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => pow_nonneg (show 0 ≤ F x from sq_nonneg _) (p+1)) i 1
  rw [one_mul] at h
  refine le_trans (b := (dist S).real {x | 1 ≤ F x ^ (p+1)}) ?_
    (h.trans ((WickMoments.hypercontractivity hs _ _ _).trans ?_))
  · refine measureReal_mono ?_
    intro x hx
    change U (covar n m) 4 w (select (Prod.mk true) x) ≤ _ at hx
    change 1 ≤ F x ^ (p+1)
    apply one_le_pow₀
    unfold F X S
    rw [gap]
    have l := floor hm hw j (select (Prod.mk false) x)
    have e : U (covar n m) 4 w (select (Prod.mk true) x) -
        U (covar n m - covar n (2^j*m)) 4 w (select (Prod.mk false) x) ≤ -1 := by linarith
    rw [← neg_sq]
    exact one_le_pow₀ (by linarith only [e])
  · exact pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (variance hm hw j) (by positivity)) _


end
end FromAxioms.WickTail

/-!
# Nelson's lower-tail estimate on the lattice

The interaction may occupy any region of bounded area. Summing the
negative tail gives an exponential moment uniform in lattice spacing,
torus size, region shape and mass m ≥ 1. The constant depends on the
area bound and the upper coupling, not on the diagonal covariance.
-/
namespace FromAxioms.NelsonStability
open Finset ProbabilityTheory WickTail WickPolynomials StableTilt MeasureTheory Filter Topology Real QuarticLattice
noncomputable section

def cap (T c : ℝ) (j : ℕ) := exp (T * (1 + c*j^2))
def tail (K : ℝ) (j : ℕ) := ((2*((j^2:ℕ):ℝ)+1)^4 * (K / 2^j))^(j^2+1)

private theorem decay {T c K : ℝ} (ht : 0 ≤ T) (hc : 0 < c) (hk : 0 ≤ K) :
    ∃ J : ℕ, ∀ j ≥ J, tail K j * cap T c (j+1) ≤ (1/2:ℝ)^j := by
  let r := T * (1 + 4*c)
  have f := (tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 2)).mul_const (81*K*exp r)
  rw [zero_mul] at f
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (f.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨max J 1,fun j hj => ?_⟩
  have j1 : 1 ≤ j := (le_max_right _ _).trans hj
  have j2 : (1:ℝ) ≤ j := by exact_mod_cast j1
  have e : (2*((j^2:ℕ):ℝ)+1)^4 * (K / 2^j) * exp r ≤ 1/2 := by
    push_cast
    apply le_trans _ (hJ j ((le_max_left _ _).trans hj)).le
    change _ ≤ (j:ℝ)^8 / 2^j * (81*K*exp r)
    have w : 2*(j:ℝ)^2+1 ≤ 3*j^2 := by nlinarith
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) w 4)
        (show 0 ≤ K/2^j by positivity)) (exp_pos r).le using 1 <;> try rfl
    ring
  have h : cap T c (j+1) ≤ exp r ^ (j^2+1) := by
    rw [cap,← Real.exp_nat_mul,exp_le_exp]
    push_cast
    unfold r
    nlinarith only [mul_nonneg ht (sq_nonneg (j:ℝ)),mul_nonneg (mul_nonneg ht hc.le)
      (show 0 ≤ 3*(j:ℝ)^2-2*j+3 by nlinarith)]
  apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ tail K j by unfold tail; positivity))
  rw [tail,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) e _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))


variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ} {t T c : ℝ}

private def cut (V : E → ℝ) (t T c : ℝ) (j : ℕ) (x : E) :=
  min (exp (-t * V x)) (cap T c j)

private theorem int_cut (hv : Continuous V) (j : ℕ) :
    Integrable (cut V t T c j) μ := by
  have h : Continuous (cut V t T c j) := by unfold cut; fun_prop
  apply (integrable_const (μ := μ) (cap T c j)).mono' h.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ cut V t T c j x from le_min (exp_pos _).le (exp_pos _).le)]
  exact min_le_right _ _

private theorem base {B : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ t) (hu : t ≤ T)
    {v : ℝ} (h : -B ≤ v) : exp (-t*v) ≤ exp (T*B) := by
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h ht,mul_le_mul_of_nonneg_right hu hb]

private theorem step (ht : 0 ≤ t) (hu : t ≤ T) (hc : 0 < c) (hv : Continuous V)
    (j : ℕ) (h : μ.real {x | V x ≤ -(1 + c*j^2)} * cap T c (j+1) ≤ (1/2:ℝ)^j) :
    (∫ x, cut V t T c (j+1) x ∂μ) ≤ (∫ x, cut V t T c j x ∂μ) + (1/2:ℝ)^j := by
  let s := {x | V x ≤ -(1 + c*j^2)}
  have hs : MeasurableSet s := measurableSet_le hv.measurable measurable_const
  have hi := (integrable_const (μ := μ) (cap T c (j+1))).indicator hs
  refine le_trans ?_ (add_le_add le_rfl h)
  change _ ≤ _ + μ.real s * _
  rw [← smul_eq_mul,← integral_indicator_const _ hs,← integral_add (int_cut hv j) hi]
  refine integral_mono (int_cut hv _) ((int_cut hv _).add hi) ?_
  intro x
  simp only
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact (min_le_right _ _).trans
      (le_add_of_nonneg_left (le_min (exp_pos _).le (exp_pos _).le))
  · rw [Set.indicator_of_notMem hx,add_zero]
    have e := le_of_not_ge (show ¬ V x ≤ -(1+c*j^2) from hx)
    unfold cut
    rw [min_eq_left (show exp (-t * V x) ≤ cap T c j from base (by positivity) ht hu e)]
    exact min_le_left _ _



private theorem sum_tail {J : ℕ} (ht : 0 ≤ t) (hu : t ≤ T) (hc : 0 < c) (hv : Stable μ V)
    (h : ∀ j ≥ J, μ.real {x | V x ≤ -(1 + c*(j:ℝ)^2)} * cap T c (j+1) ≤ (1/2:ℝ)^j) :
    (∫ x, exp (-t*V x) ∂μ) ≤ cap T c J + 2 := by
  have u (j : ℕ) (hj : J ≤ j) :
      (∫ x, cut V t T c j x ∂μ) + 2*(1/2:ℝ)^j ≤ cap T c J + 2 := by
    induction j, hj using Nat.le_induction with
    | base =>
      apply add_le_add
      · have l := integral_mono (int_cut (μ := μ) (t := t) (T := T) (c := c) hv.cont J)
          (integrable_const (cap T c J)) (fun x => min_le_right _ _)
        simpa using l
      · exact mul_le_of_le_one_right (by norm_num)
          (pow_le_one₀ (by norm_num) (by norm_num))
    | succ j hj ih =>
      have e := step ht hu hc hv.cont j (h j hj)
      rw [pow_succ]
      linarith only [e,ih]
  obtain ⟨B,hb,hb'⟩ := hv.bound
  obtain ⟨k,hk⟩ := exists_nat_gt (B/c)
  let j := max k J
  have l : B ≤ 1 + c*(j:ℝ)^2 := by
    have s : (k:ℝ) ≤ j := by exact_mod_cast le_max_left k J
    have r : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (show j ≤ j^2 by nlinarith)
    linarith only [(div_lt_iff₀ hc).mp hk,mul_le_mul_of_nonneg_left (s.trans r) hc.le]
  have e (x : E) : cut V t T c j x = exp (-t*V x) :=
    min_eq_left (base (by positivity) ht hu ((neg_le_neg l).trans (hb' x)))
  have z := u j (le_max_right _ _)
  simp_rw [e] at z
  exact (le_add_of_nonneg_right (by positivity)).trans z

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

/-- Uniform exponential integrability for every bounded interaction area
and every bounded interval of nonnegative coupling constants. -/
theorem uniform (hT : 0 ≤ T) (hL : 0 < L) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {n : ℕ} {m t : ℝ} {w : Site n → ℝ}, 1 ≤ m → Local w L →
      0 ≤ t → t ≤ T → (∫ x, exp (-t * U (covar n m) 4 w x) ∂law n m) ≤ Z := by
  have hc : 0 < cost L := by unfold cost; positivity
  have hk : 0 ≤ rate L := by unfold rate GreenScales.errorConstant GreenPowers.level; positivity
  obtain ⟨J,hj⟩ := decay hT hc hk
  refine ⟨cap T (cost L) J + 2,by unfold cap; positivity,?_⟩
  intro n m t w hm hw ht hu
  have hv := (localGrid m w hw.nonneg).stable
  rw [action hm] at hv
  apply sum_tail ht hu hc hv
  intro j hj'
  exact (mul_le_mul_of_nonneg_right (probability hm hw j (j^2)) (exp_pos _).le).trans (hj j hj')


end
end FromAxioms.NelsonStability
