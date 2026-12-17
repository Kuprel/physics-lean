import FromAxioms.SliceEnergy

/-!
# Interacting second moments in the dual energy norm

Test the two point equation with the free solution for the signed
source. The cubic remainder need only be bounded in the lattice L²
norm in its first variable, uniformly in the second.
-/
namespace FromAxioms.SliceEquation
open QuarticLattice Finset Matrix SliceEnergy
open MassiveGreen (green nonneg spacing_pos)
open SmearFourth (E Weak)
open PositiveSmear (w wp D)
open TorusDecay (B u W envelope)
open PolynomialComparison (X form)
noncomputable section
variable {n : ℕ} {t : ℝ}

def R (t : ℝ) (i j : Site n) := UniformClustering.remainder 1 t (w n) wp i j
def L (t : ℝ) := 3 + 24*t*(73*B)
def C (t : ℝ) := 18*B + 2*L t ^ 2*324

theorem cost (t : ℝ) : 0 ≤ C t := by
  have := TorusDecay.bpos
  unfold C
  positivity

theorem point (ht : Weak t) (i j : Site n) :
    |R t i j| ≤ 3 * green 1 j i + L t * u j i := by
  have h := UniformClustering.trial le_rfl ht.1.le ht.2.1
    (wp (n := n)) (fun _ => le_rfl)
  have d : |D t i i - green 1 i i| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (TorusDecay.one i i)).trans (h i i)
  have b := TreeConvolution.tree le_rfl ht.1.le wp (fun _ => le_rfl) h i j
  have k := le_of_mul_le_mul_left
    (b.trans_eq (show 24*t*(73*B) = W i j * (24*t*(73*B)*u i j) by
      rw [mul_left_comm (W i j), TorusDecay.mul, mul_one])) (show 0 < W i j from Real.exp_pos _)
  rw [R, UniformClustering.split]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_nonneg (LatticeGriffiths.positive zero_lt_one ht.1.le wp i j)]
  have a := mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 3))
    (h.upper i j) (LatticeGriffiths.positive zero_lt_one ht.1.le wp i j) (by norm_num)
  refine (add_le_add a k).trans_eq ?_
  rw [GreenScales.symmetric zero_lt_one j i, show u j i = u i j by
    rw [u,u,TorusDecay.symm]]
  unfold L
  ring

theorem square (ht : Weak t) (i j : Site n) :
    R t i j ^ 2 ≤ 18 * envelope 1 j i + 2 * L t ^ 2 * u j i ^ 2 := by
  have a : green 1 j i ^ 2 ≤ envelope 1 j i :=
    (pow_le_pow_left₀ (nonneg zero_lt_one j i)
      (le_mul_of_one_le_left (nonneg zero_lt_one j i) (TorusDecay.one j i)) 2).trans
        (TreeConvolution.env le_rfl j i).2.1
  have b := pow_le_pow_left₀ (abs_nonneg _) (point ht i j) 2
  rw [sq_abs] at b
  linarith only [a, b, sq_nonneg (3 * green 1 j i - L t * u j i)]

theorem column (ht : Weak t) (j : Site n) :
    spacing n ^ 2 * ∑ i, R t i j ^ 2 ≤ C t := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => square ht i j)
    (sq_nonneg (spacing n))).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_add, mul_left_comm (spacing n ^ 2),
    mul_left_comm (spacing n ^ 2), C]
  exact add_le_add (mul_le_mul_of_nonneg_left (TorusDecay.bound le_rfl j) (by norm_num))
    (mul_le_mul_of_nonneg_left (TorusDecay.volume j) (by positivity))

def solve (f : Site n → ℝ) := f ᵥ* (precision n 1)⁻¹

theorem solve_eq (f : Site n → ℝ) : solve f ᵥ* precision n 1 = f := by
  rw [solve, vecMul_vecMul, nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (QuarticLattice.positive n zero_lt_one).det_pos.ne'), vecMul_one]

theorem pair (f : Site n → ℝ) : f ⬝ᵥ solve f = energy (solve f) := by
  rw [← matrix, Matrix.dotProduct_mulVec, solve_eq]

variable {f : Site n → ℝ} {a : ℝ}

theorem solution (ha : 0 ≤ a) (h : Dual f a) : energy (solve f) ≤ a := by
  have e := h (solve f)
  rw [pair, sq] at e
  rcases (energy_nonneg (solve f)).eq_or_lt with p|p
  · exact p ▸ ha
  exact le_of_mul_le_mul_right e p

theorem test (ht : Weak t) (ha : 0 ≤ a) (h : Dual f a) (j : Site n) :
    |∑ i, 4 * w n i * solve f i * R t i j| ≤ 4 * Real.sqrt (a * C t) := by
  have p : ∑ i, (spacing n * solve f i) ^ 2 ≤ a := by
    simp only [mul_pow, ← mul_sum]
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
      (solution ha h)
  have q : ∑ i, (spacing n * R t i j) ^ 2 ≤ C t := by
    simp only [mul_pow, ← mul_sum]
    exact column ht j
  have e (i : Site n) : 4 * w n i * solve f i * R t i j =
      4 * ((spacing n * solve f i) * (spacing n * R t i j)) := by
    unfold w
    ring
  simp_rw [e]
  rw [← mul_sum, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul p q (sum_nonneg fun _ _ => sq_nonneg _) ha)

theorem equation (ht : Weak t) (f : Site n → ℝ) (j : Site n) :
    (∑ i, f i * D t i j) =
      solve f j - t * ∑ i, 4 * w n i * solve f i * R t i j := by
  have b := TwoPointComparison.equation zero_lt_one ht.1.le wp j (solve f)
  rw [solve_eq] at b
  exact b

theorem variance (ht : Weak t) (ha : 0 ≤ a) (h : Dual f a) :
    E t (fun x => X f x ^ 2) ≤ a + 4*t*Real.sqrt (a*C t) * ∑ j, |f j| := by
  rw [BulkTransport.second ht]
  have e (i : Site n) : ∑ j, f j * D t i j =
      solve f i - t * ∑ j, 4 * w n j * solve f j * R t j i := by
    simp_rw [PositiveSmear.symm t i]
    exact equation ht f i
  refine le_trans ?_ (add_le_add_left ((pair f).le.trans (solution ha h)) _)
  rw [dotProduct, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [e, mul_sub, sub_eq_add_neg]
  apply add_le_add le_rfl
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ht.1, mul_comm _ |f i|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (test ht ha h i) ht.1.le).trans_eq (by ring)

theorem form_eq (ht : Weak t) (f : Site n → ℝ) :
    form (BulkCorrelations.model n ht) f f = E t (fun x => X f x ^ 2) := by
  rw [BulkTransport.second ht, form]
  simp_rw [BulkCorrelations.pair ht, mul_comm (D t _ _)]

end
end FromAxioms.SliceEquation
