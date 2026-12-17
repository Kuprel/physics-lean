import FromAxioms.SliceEquation

/-!
# Uniform moment bounds for spatial profiles

A row may be chosen independently on each torus. Its location plays
no part in the bound. The sign of the spatial test is unrestricted.
-/
namespace FromAxioms.SliceMoments
open QuarticLattice Finset SliceEnergy
open MassiveGreen (spacing_pos)
open BulkDistribution (weight wp coord)
open BulkState (algebra state)
open PolynomialComparison (form X)
open SmearFourth (E Weak)
open PowerClustering (gauss)
open Filter
noncomputable section
variable {n : ℕ} {t M : ℝ} {g : Axis n → ℝ}

def Bound (M : ℝ) (g : Axis n → ℝ) : Prop :=
  ∀ j, |g j| ≤ weight (coord j) * M

theorem Bound.nn (h : Bound M g) : 0 ≤ M :=
  nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h 0)) (wp _)

theorem Bound.mass (h : Bound M g) : spacing n * ∑ j, |g j| ≤ 4 * M := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (spacing_pos n).le).trans ?_
  rw [← sum_mul, ← mul_assoc, mul_sum]
  exact mul_le_mul_of_nonneg_right (BulkDistribution.total n) h.nn

theorem Bound.size (h : Bound M g) : SliceEnergy.size g ≤ 4 * M ^ 2 := by
  have b (j : Axis n) : g j ^ 2 ≤ |g j| * M := by
    have w : weight (coord j) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left ((h j).trans (mul_le_of_le_one_left h.nn w)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => b j) (spacing_pos n).le).trans ?_
  rw [← sum_mul, ← mul_assoc, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.mass h.nn

theorem Bound.dual (h : Bound M g) (i : Axis n) : Dual (coeff i g) (16 * M ^ 2) := by
  intro v
  exact (SliceEnergy.dual i g v).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.size] : 4 * SliceEnergy.size g ≤ 16 * M ^ 2) (energy_nonneg _))

theorem Bound.dual_sub (h : Bound M g) (i j : Axis n) :
    Dual (coeff i g - coeff j g) (|coord i - coord j| * (4 * M ^ 2)) := by
  intro v
  exact (SliceEnergy.dual_sub i j g v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.size (abs_nonneg _)) (energy_nonneg _))

def cost (t a m : ℝ) := a + 4*t*Real.sqrt (a * SliceEquation.C t) * m

theorem continuous_cost (t : ℝ) : Continuous (fun p : ℝ × ℝ => cost t p.1 p.2) := by
  unfold cost
  fun_prop

theorem variance (ht : Weak t) {a : ℝ} {f : Site n → ℝ} (ha : 0 ≤ a)
    (h : Dual f a) (b : ∑ p, |f p| ≤ M) :
    E t (fun x => X f x ^ 2) ≤ cost t a M := by
  have := ht.1
  exact (SliceEquation.variance ht ha h).trans (by
    unfold cost
    gcongr)

def K (t M : ℝ) := cost t (16 * M ^ 2) (4 * M)
def J (t M d : ℝ) := cost t (|d| * (4 * M ^ 2)) (8 * M)

theorem continuous_K (t : ℝ) : Continuous (K t) := by unfold K cost; fun_prop
theorem continuous_J (t M : ℝ) : Continuous (J t M) := by unfold J cost; fun_prop

@[simp] theorem K_zero (t : ℝ) : K t 0 = 0 := by simp [K,cost]
@[simp] theorem J_zero (t M : ℝ) : J t M 0 = 0 := by simp [J,cost]

theorem single (ht : Weak t) (h : Bound M g) (i : Axis n) :
    E t (fun x => X (coeff i g) x ^ 2) ≤ K t M :=
  variance ht (by positivity : 0 ≤ 16*M^2) (h.dual i) ((total i g).le.trans h.mass)

theorem increment (ht : Weak t) (h : Bound M g) (i j : Axis n) :
    E t (fun x => X (coeff i g - coeff j g) x ^ 2) ≤ J t M (coord i - coord j) := by
  apply variance ht (by positivity) (h.dual_sub i j)
  refine (sum_le_sum fun p _ => abs_sub (coeff i g p) (coeff j g p)).trans ?_
  rw [sum_add_distrib, total, total]
  linarith only [h.mass]

theorem positive_moments (ht : Weak t) (h : Bound M g) (p : ∀ j, 0 ≤ g j)
    (i : Axis n) (k : ℕ) : E t (fun x => X (coeff i g) x ^ k) ≤ gauss (K t M) k := by
  have b : form (BulkCorrelations.model n ht) (coeff i g) (coeff i g) ≤ K t M :=
    (SliceEquation.form_eq ht _).le.trans (single ht h i)
  have q : 0 ≤ coeff i g := by
    intro z
    unfold coeff
    split
    · exact mul_nonneg (spacing_pos n).le (p z.2)
    · exact le_rfl
  rw [← BulkCorrelations.read ht]
  exact PowerClustering.moments (BulkCorrelations.model n ht) q b k le_rfl

abbrev Times := ∀ n, Axis n
abbrev Samples := ∀ n, Axis n → ℝ

def plus (g : Samples) : Samples := fun n j => max (g n j) 0
def All (M : ℝ) (g : Samples) := ∀ n, Bound M (g n)

variable {g : Samples}

theorem All.plus (h : All M g) : All M (SliceMoments.plus g) := by
  intro n j
  rw [SliceMoments.plus, abs_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (h n j)

theorem All.neg (h : All M g) : All M (-g) := by
  intro n j
  simpa only [Pi.neg_apply, abs_neg] using h n j

variable (ht : Weak t)

def positive (i : Times) (h : All M g) : algebra ht := by
  refine ⟨fun n => X (coeff (i n) (plus g n)), show BulkState.Good t _ from ⟨fun n => ?_,fun k => ?_⟩⟩
  · have q : 0 ≤ coeff (i n) (plus g n) := by
      intro z
      unfold coeff
      split
      · exact mul_nonneg (spacing_pos n).le (le_max_right _ _)
      · exact le_rfl
    exact (PolynomialComparison.insertion (BulkCorrelations.model n ht) q).poly.cone.obs
  · refine ⟨gauss (K t M) (k*2),fun n => ?_⟩
    simpa only [pow_mul] using positive_moments ht (h.plus n) (fun _ => le_max_right _ _) (i n) (k*2)

def atRow (i : Times) (h : All M g) : algebra ht :=
  positive ht i h - positive ht i h.neg

theorem read (i : Times) (h : All M g) (n : ℕ) (x : Space n) :
    (atRow ht i h).val n x = X (coeff (i n) (g n)) x := by
  change X (coeff (i n) (plus g n)) x - X (coeff (i n) (plus (-g) n)) x = _
  rw [X, X, X, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [← sub_mul]
  apply congrArg (· * x p)
  simp only [coeff, plus, Pi.neg_apply]
  split
  · rw [← mul_sub]
    rcases le_total 0 (g n p.2) with b|b
    · rw [max_eq_left b, max_eq_right (neg_nonpos.mpr b), sub_zero]
    rw [max_eq_right b, max_eq_left (neg_nonneg.mpr b), zero_sub, neg_neg]
  simp

theorem read_row (i : Times) (h : All M g) (n : ℕ) (x : Space n) :
    (atRow ht i h).val n x = row (i n) (g n) (fun p => x p) := by
  rw [read, ← dot]
  rfl

theorem positive_bound (i : Times) (h : All M g) (k : ℕ) :
    state ht ((positive ht i h ^ k)^2) ≤ gauss (K t M) (k*2) := by
  apply le_of_tendsto (BulkState.tendsto ht _)
  refine Eventually.of_forall fun n => ?_
  have b := positive_moments ht (h.plus n) (fun _ => le_max_right _ _) (i n) (k*2)
  simp only [pow_mul] at b
  exact b

def moment (t M : ℝ) (k : ℕ) := ((2:ℝ)^k)^2 * (gauss (K t M) (k*2) + gauss (K t M) (k*2))

theorem continuous_moment (t : ℝ) (k : ℕ) : Continuous (fun M => moment t M k) := by
  have b := (BulkDistribution.continuous_gauss (k*2)).comp (continuous_K t)
  exact continuous_const.mul (b.add b)

private theorem subtraction {a b : ℝ} (k : ℕ) :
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

theorem moments (i : Times) (h : All M g) (k : ℕ) :
    state ht ((atRow ht i h ^ k)^2) ≤ moment t M k := by
  have u := BulkDistribution.mono ht (F := ((atRow ht i h ^ k)^2))
    (G := ((2:ℝ)^k)^2 • (((positive ht i h)^k)^2 + ((positive ht i h.neg)^k)^2))
    (fun _ _ => subtraction k)
  rw [map_smul,map_add,smul_eq_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_left
    (add_le_add (positive_bound ht i h k) (positive_bound ht i h.neg k)) (sq_nonneg _))

end
end FromAxioms.SliceMoments
