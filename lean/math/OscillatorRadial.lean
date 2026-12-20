import math.FermionGround

/-!
# Radial part of the matrix Laplacian

Restrict a conjugation invariant matrix polynomial to the diagonal and
multiply by the filled-level determinant. The ordinary oscillator
Laplacian of the result is the image of the matrix Laplacian.
No exceptional set of eigenvalues needs to be removed.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset

variable {n : ℕ}

/-- The directional derivative along the polynomial gradient of u. -/
def along (u v : Poly (Fin n)) := ∑ i, pderiv i u * pderiv i v

theorem along_mul (u v w : Poly (Fin n)) :
    along u (v * w) = along u v * w + v * along u w := by
  simp only [along, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem along_diff (u : Poly (Fin n)) (i j : Fin n) :
    along u (X j - X i) = pderiv j u - pderiv i u := by
  simp [along, map_sub, mul_sub, Finset.sum_sub_distrib, pderiv_X, Pi.single_apply, mul_ite]

theorem along_prod {ι : Type*} (u : Poly (Fin n)) (s : Finset ι)
    (v c : ι → Poly (Fin n)) (h : ∀ i ∈ s, along u (v i) = c i * v i) :
    along u (∏ i ∈ s, v i) = (∑ i ∈ s, c i) * ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [along]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, along_mul, h a (mem_insert_self _ _),
      ih (fun i hi => h i (mem_insert_of_mem hi))]
    ring

def cross (f : Poly (Entry n)) (i j : Fin n) :=
  restrict (pderiv (j,i) (pderiv (i,j) f))

theorem cross_symm (f : Poly (Entry n)) (i j : Fin n) : cross f i j = cross f j i := by
  rw [cross, cross, mixed]

theorem sea_derivative {f : Poly (Entry n)} (hf : Invariant f) :
    along (restrict f) (sea n) = (∑ i, ∑ j ∈ Ioi i, cross f i j) * sea n := by
  rw [sea_prod]
  apply along_prod
  intro i _
  apply along_prod
  intro j _
  rw [along_diff, cross_symm f i, mul_comm]
  exact (divided hf j i).symm

theorem lap_prod (u v : Poly (Fin n)) :
    lap id (u*v) = lap id u * v + 2 * along u v + u * lap id v := by
  simp only [lap_apply, along, id_eq, pderiv_mul, map_add, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem triangle {R : Type*} [CommRing R] (a : Fin n → Fin n → R)
    (symm : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j = (∑ i, a i i) + 2 * ∑ i, ∑ j ∈ Ioi i, a i j := by
  have e (i : Fin n) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  have row (i : Fin n) : ∑ j, a i j = a i i + (∑ j ∈ Ioi i, a i j) +
      ∑ j, if j < i then a j i else 0 := by
    have d : a i i = ∑ j, if i = j then a i j else 0 := by simp
    rw [d, e, sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [lt, lt.ne, not_lt_of_gt lt]
    · simp [eq]
    · simp [gt, gt.ne', not_lt_of_gt gt, symm j i]
  simp_rw [row, Finset.sum_add_distrib, e, sum_filter, two_mul]
  rw [Finset.sum_comm (f := fun i j => if j < i then a j i else 0), add_assoc]

def radial (f : Poly (Entry n)) := restrict f * sea n

theorem radial_lap {f : Poly (Entry n)} (hf : Invariant f) :
    radial (lap Prod.swap f) = lap id (radial f) := by
  have e : restrict (lap Prod.swap f) = ∑ i, ∑ j, cross f i j := by
    rw [lap_apply, Fintype.sum_prod_type, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_sum]
    exact sum_congr rfl fun j _ => cross_symm f j i
  have d : (∑ i, cross f i i) = lap id (restrict f) := by
    simp only [cross, restrict_d, lap_apply, id_eq]
  rw [radial, radial, e, triangle _ (cross_symm f), d, lap_prod, sea_harmonic,
    sea_derivative hf]
  ring

end
end Theory.MatrixOscillator
