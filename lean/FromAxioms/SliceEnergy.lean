import FromAxioms.BulkTransport

/-!
# The discrete trace bound for a sharp time

Only the kinetic term in the time direction is used. We average over a
unit interval of the periodic lattice, so the constants work even on the
smallest torus. The second estimate controls differences in the dual
energy norm, which also applies to signed sources.
-/
namespace FromAxioms.SliceEnergy
open QuarticLattice MassiveGreen Finset Matrix
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ}

def energy (v : Site n → ℝ) :=
  spacing n ^ 2 * (∑ p, v p ^ 2) + ∑ e, diff v e ^ 2

theorem energy_nonneg (v : Site n → ℝ) : 0 ≤ energy v := by
  unfold energy
  positivity

theorem matrix (v : Site n → ℝ) : v ⬝ᵥ (precision n 1 *ᵥ v) = energy v := by
  rw [precision, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial, vecMul_transpose, gradient_eq, one_mul]
  simp only [energy, sq, dotProduct]

def size (g : Axis n → ℝ) := spacing n * ∑ j, g j ^ 2
def row (i : Axis n) (g : Axis n → ℝ) (v : Site n → ℝ) :=
  spacing n * ∑ j, g j * v (i,j)

theorem size_nonneg (g : Axis n → ℝ) : 0 ≤ size g :=
  mul_nonneg (spacing_pos n).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem cauchy (g f : Axis n → ℝ) :
    (spacing n * ∑ j, g j * f j) ^ 2 ≤ spacing n * size g * ∑ j, f j ^ 2 := by
  rw [mul_pow, size, ← mul_assoc, ← sq (spacing n), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem rows (g : Axis n → ℝ) (v : Site n → ℝ) :
    spacing n * ∑ i, row i g v ^ 2 ≤ size g * energy v := by
  have h := sum_le_sum (s := univ) fun (i : Axis n) _ => cauchy g (fun j => v (i,j))
  refine (mul_le_mul_of_nonneg_left h (spacing_pos n).le).trans ?_
  rw [← mul_sum, energy, Fintype.sum_prod_type (f := fun p : Site n => v p ^ 2)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => sq_nonneg _)) (size_nonneg g))

theorem changes (g : Axis n → ℝ) (v : Site n → ℝ) :
    ∑ i, (row (i+1) g v - row i g v) ^ 2 ≤ spacing n * size g * energy v := by
  have h : ∀ i, (row (i+1) g v - row i g v) ^ 2 ≤
      spacing n * size g * ∑ j, diff v ((i,j),0) ^ 2 := by
    intro i
    rw [row, row, ← mul_sub, ← sum_sub_distrib]
    simp only [← mul_sub]
    exact cauchy g (fun j => v (i+1,j) - v (i,j))
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (spacing_pos n).le (size_nonneg g))
  unfold energy
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    single_le_sum (f := fun d => diff v ((_,_),d) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ 0)

theorem partial_sum (q : Axis n → ℝ) (hq : ∀ j, 0 ≤ q j) (i : Axis n) (k : ℕ)
    (hk : k ≤ (n+1)*(n+1)) :
    ∑ a ∈ range k, q (i + a) ≤ ∑ j, q j := by
  have inj : Set.InjOn (fun a : ℕ => i + (a : Axis n)) (range k) := by
    intro a ha b hb hab
    have h := congrArg Fin.val (add_left_cancel hab : (a : Axis n) = (b : Axis n))
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hk),
      Nat.mod_eq_of_lt ((mem_range.mp hb).trans_le hk)] at h
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hq j)

theorem path (q : Axis n → ℝ) (i : Axis n) (k : ℕ) (hk : k ≤ (n+1)*(n+1)) :
    (q (i + k) - q i) ^ 2 ≤ (k:ℝ) * ∑ j, (q (j+1) - q j) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ))
    (fun a => q (i + (a+1:ℕ)) - q (i + a))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [sum_range_sub (fun a : ℕ => q (i + a)), Nat.cast_zero, add_zero] at h
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (partial_sum (fun j => (q (j+1) - q j) ^ 2) (fun _ => sq_nonneg _) i k hk) (by positivity))

open BulkDistribution (coord)
open BulkTransport (index location)

theorem along (g : Axis n → ℝ) (v : Site n → ℝ) (i : Axis n) (k : ℕ)
    (hk : k ≤ (n+1)*(n+1)) :
    (row (i+(k : Axis n)) g v - row i g v) ^ 2 ≤ (k:ℝ) * spacing n * size g * energy v := by
  refine (path (fun j => row j g v) i k hk).trans ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using changes g v) (by positivity)

theorem window (n : ℕ) : n+1 ≤ (n+1)*(n+1) :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem unit (n : ℕ) : ((n:ℝ)+1) * spacing n = 1 :=
  mul_inv_cancel₀ (by positivity)

theorem trace (i : Axis n) (g : Axis n → ℝ) (v : Site n → ℝ) :
    row i g v ^ 2 ≤ 4 * size g * energy v := by
  have p := spacing_pos n
  have q := size_nonneg g
  have r := energy_nonneg v
  have h (k : ℕ) (hk : k ∈ range (n+1)) :
      row i g v ^ 2 ≤ 2 * row (i+(k : Axis n)) g v ^ 2 + 2 * (size g * energy v) := by
    have h₁ := (mem_range.mp hk).le
    have h₂ : (k:ℝ) * spacing n ≤ 1 := (mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast h₁) p.le).trans_eq (unit n)
    have h₃ := (along g v i k (h₁.trans (window n))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ q) r)
    linarith only [h₃, sq_nonneg (2 * row (i+(k : Axis n)) g v - row i g v)]
  have H := mul_le_mul_of_nonneg_left (sum_le_sum h) p.le
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
  have A := (mul_le_mul_of_nonneg_left (partial_sum (fun j => row j g v ^ 2)
    (fun _ => sq_nonneg _) i (n+1) (window n)) p.le).trans (rows g v)
  have e (x : ℝ) : spacing n * (((n:ℝ)+1)*x) = x := by
    rw [← mul_assoc, mul_comm (spacing n), unit, one_mul]
  rw [e, mul_add, e] at H
  linarith only [A,H]

theorem difference_of_le (i j : Axis n) (h : index i ≤ index j)
    (g : Axis n → ℝ) (v : Site n → ℝ) :
    (row j g v - row i g v) ^ 2 ≤ |coord j - coord i| * size g * energy v := by
  let k := (index j - index i).toNat
  have e : (k : ℤ) = index j - index i := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have b : k ≤ (n+1)*(n+1) := by
    have a := i.isLt
    have c := j.isLt
    unfold index at e h
    split_ifs at e h <;> omega
  have d : i + (k:Axis n) = j := by
    have s := congrArg (fun a : ℤ => (a:Axis n)) e
    simp only [Int.cast_natCast, Int.cast_sub, BulkTransport.cast] at s
    rw [s, add_sub_cancel]
  have r : |coord j - coord i| = (k:ℝ)*spacing n := by
    rw [location, location, ← sub_mul, ← Int.cast_sub, ← e, Int.cast_natCast,
      abs_of_nonneg (mul_nonneg (by positivity) (spacing_pos n).le)]
  rw [r]
  simpa only [d] using along g v i k b

theorem difference (i j : Axis n) (g : Axis n → ℝ) (v : Site n → ℝ) :
    (row j g v - row i g v) ^ 2 ≤ |coord j - coord i| * size g * energy v := by
  rcases le_total (index i) (index j) with h|h
  · exact difference_of_le i j h g v
  rw [sub_sq_comm, abs_sub_comm]
  exact difference_of_le j i h g v

def coeff (i : Axis n) (g : Axis n → ℝ) (p : Site n) :=
  if p.1 = i then spacing n * g p.2 else 0

theorem dot (i : Axis n) (g : Axis n → ℝ) (v : Site n → ℝ) :
    coeff i g ⬝ᵥ v = row i g v := by
  rw [dotProduct, Fintype.sum_prod_type, row, mul_sum, sum_comm]
  simp [coeff, ite_mul, mul_assoc]

theorem total (i : Axis n) (g : Axis n → ℝ) :
    ∑ p, |coeff i g p| = spacing n * ∑ j, |g j| := by
  rw [Fintype.sum_prod_type, mul_sum, sum_comm]
  simp [coeff, apply_ite abs, abs_mul, abs_of_pos (spacing_pos n)]

def Dual (f : Site n → ℝ) (a : ℝ) : Prop :=
  ∀ v, (f ⬝ᵥ v) ^ 2 ≤ a * energy v

theorem dual (i : Axis n) (g : Axis n → ℝ) :
    Dual (coeff i g) (4 * size g) := by
  intro v
  rw [dot]
  exact trace i g v

theorem dual_sub (i j : Axis n) (g : Axis n → ℝ) :
    Dual (coeff i g - coeff j g) (|coord i - coord j| * size g) := by
  intro v
  rw [sub_dotProduct, dot, dot]
  exact difference j i g v

end
end FromAxioms.SliceEnergy
