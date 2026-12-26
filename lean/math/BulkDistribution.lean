import math.BulkState

/-!
# Schwartz smearings of the interacting bulk field

Use the representative of each torus site closest to zero in each
coordinate. A product weight has a uniformly summable mesh integral.
It thus controls both the total mass and the per-cell size of the
positive and negative parts of every real Schwartz test.
-/
namespace Theory.BulkDistribution
open QuarticLattice MassiveGreen Finset Filter Topology BulkState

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
      rw [Fin.val_neg,ite_eq_right u,neg_mul,weight,abs_neg]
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

open PowerClustering (gauss)
open StableTilt QuarticGibbs

theorem continuous_size : Continuous size := by
  have h : Continuous fun f : Test => sizes.sup (schwartzSeminormFamily ℝ Plane ℝ) f :=
    Seminorm.continuous_finsetSup fun i _ =>
      (schwartz_withSeminorms ℝ Plane ℝ).continuous_seminorm i
  unfold size
  exact continuous_const.mul h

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

variable {Y : Type} [TopologicalSpace Y]

variable {I : Type} {f : I → Y → Test}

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
  next a => rw [ite_eq_left (by omega)]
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

end
end Theory.BulkDistribution
