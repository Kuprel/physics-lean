import FromAxioms.BulkState

/-!
# Schwartz smearings of the interacting bulk field

Use the representative of each torus site closest to zero in each
coordinate. A product weight has a uniformly summable mesh integral.
It thus controls both the total mass and the per-cell size of the
positive and negative parts of every real Schwartz test.
-/
namespace FromAxioms.BulkDistribution
open QuarticLattice MassiveGreen Finset Filter Topology BulkState
open SmearFourth (Weak)
open BulkCorrelations (Sample)
open PolynomialComparison (X)
open scoped SchwartzMap
noncomputable section
variable {n : ℕ}

abbrev Plane := ℝ × ℝ
abbrev Test := 𝓢(Plane,ℝ)

def sizes : Finset (ℕ × ℕ) := Finset.Iic (4,0)
def size (f : Test) := 2^4 * sizes.sup (schwartzSeminormFamily ℝ Plane ℝ) f

theorem size_pos (f : Test) : 0 ≤ size f := mul_nonneg (by norm_num) (apply_nonneg _ _)

def coord (i : Axis n) : ℝ :=
  if i.val ≤ (n+1)*(n+1)-i.val then (i.val:ℝ)*spacing n
  else -(((n+1)*(n+1)-i.val : ℕ):ℝ)*spacing n

def point (i : Site n) : Plane := (coord i.1,coord i.2)

def weight (x : ℝ) := ((1+|x|)^2)⁻¹

theorem wp (x : ℝ) : 0 < weight x := by unfold weight; positivity

theorem decay (f : Test) (z : Plane) : |f z| ≤ weight z.1 * weight z.2 * size f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
    (k := 4) (n := 0) le_rfl le_rfl f z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  rw [weight,weight,← mul_inv,le_inv_mul_iff₀ (by positivity)]
  apply le_trans _ h
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,show (4:ℕ) = 2+2 by decide,pow_add]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem mesh (n : ℕ) : ∑ i : Axis n, spacing n * weight (i.val * spacing n) ≤ 2 := by
  let h := spacing n
  have p : 0 < h := spacing_pos n
  have q : h ≤ 1 := by
    unfold h spacing
    exact inv_le_one_of_one_le₀ (by simp)
  let g (j : ℕ) := 2/(1+j*h)
  have a (i : ℕ) : h * weight (i*h) ≤ g i - g (i+1) := by
    have b : 0 < 1+i*h := by positivity
    have c : 0 < 1+(i+1)*h := by positivity
    simp only [weight,abs_of_nonneg (by positivity : 0 ≤ i*h),g,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith only [p,q,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) p.le,
      mul_le_mul_of_nonneg_left q p.le]
  rw [Fin.sum_univ_eq_sum_range (fun i => h*weight (i*h))]
  refine (sum_le_sum (fun i _ => a i)).trans ?_
  rw [sum_range_sub']
  unfold g
  simp only [Nat.cast_zero,zero_mul,add_zero,div_one]
  exact sub_le_self _ (by positivity)

theorem total (n : ℕ) : ∑ i : Axis n, spacing n * weight (coord i) ≤ 4 := by
  let g (i : Axis n) := spacing n * weight (i.val * spacing n)
  have p (i : Axis n) : 0 ≤ g i := mul_nonneg (spacing_pos n).le (wp _).le
  have q (i : Axis n) : spacing n * weight (coord i) ≤ g i + g (-i) := by
    unfold coord
    split
    · exact le_add_of_nonneg_right (p _)
    next h =>
      apply le_add_of_nonneg_of_le (p _)
      have u : i ≠ 0 := by intro e; subst i; simp at h
      unfold g
      rw [Fin.val_neg,if_neg u,neg_mul,weight,abs_neg]
      exact le_rfl
  refine (sum_le_sum (fun i _ => q i)).trans ?_
  have e : ∑ i, g (-i) = ∑ i, g i := Equiv.sum_comp (Equiv.neg (Axis n)) g
  rw [sum_add_distrib,e]
  have a : ∑ i, g i ≤ 2 := mesh n
  linarith only [a]

def coeff (f : Test) (i : Site n) := spacing n^2 * f (point i)

theorem bound (f : Test) (i : Site n) :
    |coeff f i| ≤ (spacing n * weight (coord i.1)) * (spacing n * weight (coord i.2)) * size f := by
  rw [coeff,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (decay f (point i)) (sq_nonneg _)).trans_eq (by
    unfold point; dsimp; ring)

theorem mass (f : Test) (n : ℕ) : ∑ i : Site n, |coeff f i| ≤ 16*size f := by
  refine (sum_le_sum (fun i _ => bound f i)).trans ?_
  let g (i : Axis n) := spacing n * weight (coord i)
  rw [← sum_mul,Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (size_pos f)
  have a : 0 ≤ ∑ i, g i := sum_nonneg fun _ _ => mul_nonneg (spacing_pos n).le (wp _).le
  rw [mul_sum]
  change (∑ i,g i)*(∑ i,g i) ≤ 16
  exact (mul_self_le_mul_self a (total n)).trans (by norm_num)

theorem cell (f : Test) (i : Site n) : |coeff f i| ≤ 16*size f * spacing n^2 := by
  rw [coeff,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := decay f (point i)
  have r (x : ℝ) : weight x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul (r _) (r _) (wp _).le zero_le_one).trans (by norm_num)) (size_pos f))

def part (f : Test) (i : Site n) := max (coeff f i) 0

theorem samplePart (f : Test) (n : ℕ) : Sample (16*size f) (part f : Site n → ℝ) := by
  have h (i : Site n) : part f i ≤ |coeff f i| := max_le (le_abs_self _) (abs_nonneg _)
  exact ⟨fun _ => le_max_right _ _,fun i => (h i).trans (cell f i),
    (sum_le_sum fun i _ => h i).trans (mass f n)⟩

variable {t : ℝ} (ht : Weak t)

def smear (f : Test) : algebra ht :=
  field ht (samplePart f) - field ht (samplePart (-f))

theorem read (f : Test) (n : ℕ) (x : Space n) : (smear ht f).val n x = X (coeff f) x := by
  change X (part f) x - X (part (-f)) x = _
  simp only [X,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul]
  apply congrArg (· * x i)
  have h : coeff (-f) i = -coeff f i := by simp [coeff]
  rw [part,part,h]
  rcases le_total 0 (coeff f i) with a|a
  · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]

def Φ : Test →ₗ[ℝ] algebra ht where
  toFun := smear ht
  map_add' f g := by
    apply Subtype.ext
    funext n x
    change (smear ht (f+g)).val n x = (smear ht f).val n x + (smear ht g).val n x
    simp [read,X,coeff,mul_add,add_mul,sum_add_distrib]
  map_smul' a f := by
    apply Subtype.ext
    funext n x
    change (smear ht (a • f)).val n x = a * (smear ht f).val n x
    rw [read,read,X,X,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [coeff]
    ring

theorem centered (f : Test) : state ht (Φ ht f) = 0 := by
  change state ht (_ - _) = 0
  rw [map_sub,BulkState.centered,BulkState.centered,sub_zero]

open PowerClustering (gauss)
open StableTilt QuarticGibbs

theorem continuous_size : Continuous size := by
  apply continuous_const.mul
  exact Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ Plane ℝ).continuous_seminorm i

def envelope (k : ℕ) (f : Test) : ℝ :=
  let M := 16*size f
  gauss (M*(M+M)) (k*2)

def momentBound (k : ℕ) (f : Test) :=
  ((2:ℝ)^k)^2 * (envelope k f + envelope k (-f))

theorem continuous_gauss (k : ℕ) : Continuous (fun a => gauss a k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more k a _ => exact (continuous_const.mul a).mul continuous_id

theorem continuous_bound (k : ℕ) : Continuous (momentBound k) := by
  have c : Continuous (fun f => 16*size f) := continuous_const.mul continuous_size
  have u : Continuous (envelope k) := (continuous_gauss (k*2)).comp (c.mul (c.add c))
  exact continuous_const.mul (u.add (u.comp continuous_neg))

theorem zero_bound : momentBound 1 0 = 0 := by
  simp [momentBound,envelope,size,gauss]

theorem part_bound (f : Test) (k : ℕ) :
    state ht ((field ht (samplePart f)^k)^2) ≤ envelope k f := by
  apply le_of_tendsto (BulkState.tendsto ht _)
  refine Eventually.of_forall fun n => ?_
  have b := BulkCorrelations.powers ht (samplePart f n) (k*2)
  simp only [pow_mul] at b
  exact b

private theorem abs_bound {a b : ℝ} (k : ℕ) :
    ((a-b)^k)^2 ≤ (2^k:ℝ)^2 * ((a^k)^2 + (b^k)^2) := by
  have e : |a-b| ≤ 2 * max |a| |b| := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  rw [← sq_abs,abs_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) e k) 2).trans
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h,← abs_pow,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,← abs_pow,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem mono {F G : algebra ht} (p : ∀ (n : ℕ) (x : Space n), F.val n x ≤ G.val n x) :
    state ht F ≤ state ht G :=
  le_of_tendsto_of_tendsto (BulkState.tendsto ht F) (BulkState.tendsto ht G)
    (Eventually.of_forall fun n => HermiteResponse.mono (grid n 1).stable ht.1.le
      (BulkState.obs ht F n) (BulkState.obs ht G n) (p n))

theorem moments (f : Test) (k : ℕ) :
    state ht ((Φ ht f^k)^2) ≤ momentBound k f := by
  have u := mono ht (F := ((Φ ht f ^ k)^2))
    (G := ((2:ℝ)^k)^2 • (((field ht (samplePart f))^k)^2 +
      ((field ht (samplePart (-f)))^k)^2)) (fun _ _ => abs_bound k)
  rw [map_smul,map_add,smul_eq_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_left
    (add_le_add (part_bound ht f k) (part_bound ht (-f) k)) (sq_nonneg _))

theorem cs (x y : algebra ht) :
    state ht (x*y)^2 ≤ state ht (x^2)*state ht (y^2) := by
  have p (c : ℝ) : 0 ≤ state ht (x^2)+2*c*state ht (x*y)+c^2*state ht (y^2) := by
    have h := BulkState.positive ht (x+c • y)
    rw [add_sq,smul_pow,mul_smul_comm, map_add,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul] at h
    simp only [two_mul,add_mul,map_add] at h
    linarith only [h]
  rcases (BulkState.positive ht y).eq_or_lt with q|q
  · by_cases k : state ht (x*y) = 0
    · rw [k,← q]; simp
    have b := p (-(state ht (x^2)+1)/(2*state ht (x*y)))
    rw [← q,mul_zero,add_zero,show 2 * (-(state ht (x^2)+1)/(2*state ht (x*y))) *
      state ht (x*y) = -(state ht (x^2)+1) by field_simp] at b
    linarith only [b]
  have b := p (-(state ht (x*y))/state ht (y^2))
  field_simp at b
  linarith

variable {Y : Type} [TopologicalSpace Y]

def Bounded (F : Y → algebra ht) : Prop :=
  ∀ k : ℕ, ∃ g : Y → ℝ, Continuous g ∧ ∀ x, state ht ((F x^k)^2) ≤ g x

theorem Bounded.const (a : algebra ht) : Bounded ht (fun _ : Y => a) :=
  fun _ => ⟨_,continuous_const,fun _ => le_rfl⟩

theorem Bounded.mul {F G : Y → algebra ht} (u : Bounded ht F) (v : Bounded ht G) :
    Bounded ht (fun x => F x*G x) := by
  intro k
  obtain ⟨a,ha,ba⟩ := u (k*2)
  obtain ⟨b,hb,bb⟩ := v (k*2)
  refine ⟨_,ha.add hb,fun x => ?_⟩
  have p := BulkState.positive ht ((F x^k)^2 - (G x^k)^2)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at p
  have y := ba x
  have z := bb x
  rw [pow_mul] at y z
  rw [mul_pow,mul_pow]
  change _ ≤ a x + b x
  linarith only [p,y,z,BulkState.positive ht ((F x^k)^2),BulkState.positive ht ((G x^k)^2)]

theorem Bounded.field {f : Y → Test} (h : Continuous f) :
    Bounded ht (fun y => Φ ht (f y)) :=
  fun k => ⟨_,(continuous_bound k).comp h,fun x => moments ht (f x) k⟩

theorem small {f : Y → Test} (h : Continuous f) {F : Y → algebra ht}
    (u : Bounded ht F) (x : Y) :
    Tendsto (fun y => state ht ((Φ ht (f y) - Φ ht (f x))*F y)) (𝓝 x) (𝓝 0) := by
  obtain ⟨g,hg,b⟩ := u 1
  simp only [pow_one] at b
  have k : Tendsto (fun y => Real.sqrt (momentBound 1 (f y - f x)*g y)) (𝓝 x) (𝓝 0) := by
    have a := (((continuous_bound 1).comp (h.sub (continuous_const (y := f x)))).mul hg).sqrt
    simpa only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply,sub_self,zero_bound,zero_mul,Real.sqrt_zero]
      using a.tendsto x
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ k
  intro y
  rw [← map_sub]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have p := moments ht (f y - f x) 1
  rw [pow_one] at p
  exact (cs ht _ _).trans (mul_le_mul p (b y) (BulkState.positive ht _)
    ((BulkState.positive ht _).trans p))

variable {I : Type} {f : I → Y → Test}

theorem bounded_prod (s : Finset I) (h : ∀ i, Continuous (f i)) :
    Bounded ht (fun y => ∏ i ∈ s, Φ ht (f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bounded.const (Y := Y) ht 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact Bounded.mul ht (Bounded.field ht (h i)) ih

theorem insertions (s : Finset I) (h : ∀ i, Continuous (f i)) (a : algebra ht) :
    Continuous (fun y => state ht (a * ∏ i ∈ s, Φ ht (f i y))) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp only [prod_empty,mul_one]; exact continuous_const
  | @insert i s hi ih =>
    apply continuous_iff_continuousAt.mpr
    intro x
    have c := small ht (h i) (Bounded.mul ht (Bounded.const ht a) (bounded_prod ht s h)) x
    have p := c.add ((ih (a * Φ ht (f i x))).tendsto x)
    simp only [zero_add] at p
    simp only [prod_insert hi]
    rw [ContinuousAt,← mul_assoc a (Φ ht (f i x))]
    apply p.congr
    intro y
    simp only [← map_add]
    apply congrArg (state ht)
    ring

/-- Joint continuity for every number of insertions in the ordinary
Schwartz topology, including signed and overlapping tests. -/
theorem joint (k : ℕ) : Continuous (fun f : Fin k → Test =>
    state ht (∏ i, Φ ht (f i))) := by
  simpa only [one_mul] using insertions ht (f := fun i (f : Fin k → Test) => f i)
    univ (fun i => continuous_apply i) 1

open scoped ContDiff

def probe : Test :=
  (SmoothProbe.supported.comp_homeomorph (Homeomorph.subRight ((1/2,1/2) : Plane))).toSchwartzMap
    (SmoothProbe.smooth.comp (show ContDiff ℝ ∞ (fun z : Plane => z - (1/2,1/2)) from
      contDiff_id.sub contDiff_const))

theorem bump_eq (hn : 3 ≤ n) (i : Axis n) :
    SmoothProbe.bump (coord i - 1/2) = SmoothProbe.value i := by
  rw [SmoothProbe.sample_axis (by omega) i]
  have h : 4*(n+1) ≤ (n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  unfold coord SmoothProbe.coord
  split
  next a => rw [if_pos (by omega)]
  next a =>
    split
    next b =>
      have k : (2:ℝ)*(n+1) ≤ i.val := by exact_mod_cast (show 2*(n+1) ≤ i.val by omega)
      have m : (n:ℝ)+1 ≤ (((n+1)*(n+1)-i.val:ℕ):ℝ) := by
        exact_mod_cast (show n+1 ≤ (n+1)*(n+1)-i.val by omega)
      have e : ((n:ℝ)+1)*spacing n = 1 := mul_inv_cancel₀ (by positivity)
      have p := (spacing_pos n).le
      conv_lhs => rw [← SmoothProbe.bump.neg]
      rw [SmoothProbe.zero _ (by linarith only [e,mul_le_mul_of_nonneg_right m p]),
        SmoothProbe.zero _ (by linarith only [e,mul_le_mul_of_nonneg_right k p])]
    next b =>
      rw [Nat.cast_sub i.isLt.le,neg_sub]

theorem evaluate (hn : 3 ≤ n) (i : Site n) : coeff probe i = PositiveSmear.f n i := by
  change spacing n^2 * (SmoothProbe.bump (coord i.1-1/2)*SmoothProbe.bump (coord i.2-1/2)) = _
  rw [bump_eq hn,bump_eq hn]
  rfl

theorem same (k : ℕ) : state ht (Φ ht probe ^ k) = state ht (sample ht ^ k) := by
  apply tendsto_nhds_unique_of_eventuallyEq (BulkState.tendsto ht _) (BulkState.tendsto ht _)
  filter_upwards [(eventually_ge_atTop 3).filter_mono
    ((SchwingerLimit.refines _).trans QuarticTori.large)] with n hn
  apply congrArg (SmearFourth.E (n := n) t)
  funext x
  change (smear ht probe).val n x ^ k = X (PositiveSmear.f n) x ^ k
  rw [read,funext (evaluate hn)]

theorem nonGaussian :
    state ht (Φ ht probe ^ 4) - 3*(state ht (Φ ht probe ^ 2))^2 < 0 := by
  rw [same,same]
  exact (BulkState.strict ht).1.trans_lt (BulkState.strict ht).2

end
end FromAxioms.BulkDistribution
