import math.EinsteinJetPolynomial

/-!
# Keeping a realizing frame invertible on the whole coordinate space

Prescribe upper triangular entries. Exponentiate the diagonal entries.
Since these entries and their first derivatives vanish before
exponentiation at the origin, the operation preserves their second and
third derivatives exactly. The resulting determinant is a unit.
-/
namespace Theory.EinsteinGeometry.Realization
noncomputable section
open Matrix Lovelock FirstOrderAction
open scoped ContDiff

def exponential (f : F) : F :=
  ⟨fun x => Real.exp (f.val x),(show ContDiff ℝ ∞ f.val from f.property).exp⟩

theorem exponential_unit (f : F) : exponential f * exponential (-f) = 1 := by
  apply Subtype.ext
  funext x
  simp [exponential,← Real.exp_add]

theorem exponential_rate (i : Idx) (f : F) : D i (exponential f) = exponential f * D i f := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => Real.exp (f.val y)) x (Pi.single i 1) = _
  have h : ContDiff ℝ ∞ f.val := f.property
  rw [((h.differentiable (by simp) x).hasFDerivAt.exp).fderiv]
  rfl

def weight (a b : Idx) : ℝ :=
  if a = b then sign a / 2 else if a < b then sign a else 0

theorem weight_id (a b : Idx) : sign a * weight a b + sign b * weight b a = 1 := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [weight,h,h.ne,h.ne',h.not_gt,sign_sq]
  · simp only [weight,ite_true,← mul_div_assoc,sign_sq]
    norm_num
  · simp [weight,h,h.ne,h.ne',h.not_gt,sign_sq]

variable (q : Lovelock.Jet) (r : Idx → Lovelock.Jet)

def entry (a b : Idx) := weight a b • polynomial q r a b

def basis : Mat 4 F := Matrix.of fun a b =>
  if a = b then exponential (entry q r a b) else entry q r a b

theorem triangular : (basis q r).IsUpperTriangular := by
  intro a b h
  change b < a at h
  simp [basis,entry,weight,h.ne',h.not_gt]

theorem basis_unit : IsUnit (basis q r) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_isUpperTriangular (triangular q r),
    isUnit_iff_exists_inv]
  refine ⟨∏ i, exponential (-entry q r i i),?_⟩
  rw [← Finset.prod_mul_distrib]
  simp only [basis,of_apply,ite_true,exponential_unit,Finset.prod_const_one]

theorem entry_zero (a b : Idx) : atZero (entry q r a b) = 0 := by
  rw [entry,map_smul,zero_jet,smul_zero]

theorem entry_first (a b i : Idx) : atZero (D i (entry q r a b)) = 0 := by
  rw [entry,Derivation.map_smul,map_smul,first_jet,smul_zero]

theorem diagonal_value (a b : Idx) : atZero (exponential (entry q r a b)) = 1 :=
  (congrArg Real.exp (entry_zero q r a b)).trans Real.exp_zero

theorem basis_zero (a b : Idx) : atZero (basis q r a b) = if a = b then 1 else 0 := by
  simp only [basis,of_apply,apply_ite atZero,diagonal_value,entry_zero]

theorem basis_first (a b i : Idx) : atZero (D i (basis q r a b)) = 0 := by
  simp only [basis,of_apply]
  split <;> simp [exponential_rate,entry_first]

theorem basis_second (a b i j : Idx) :
    atZero (D i (D j (basis q r a b))) = weight a b * q.val a b i j := by
  have e : atZero (D i (D j (entry q r a b))) = weight a b * q.val a b i j := by
    rw [entry,Derivation.map_smul,Derivation.map_smul,map_smul,second_jet,smul_eq_mul]
  simp only [basis,of_apply]
  split <;> simp [exponential_rate,Derivation.leibniz,diagonal_value,entry_first,e]

theorem basis_third (hr : Third r) (a b i j k : Idx) :
    atZero (D k (D i (D j (basis q r a b)))) = weight a b * (r k).val a b i j := by
  have e : atZero (D k (D i (D j (entry q r a b)))) = weight a b * (r k).val a b i j := by
    simp only [entry,Derivation.map_smul,map_smul,third_jet _ _ hr,smul_eq_mul]
  simp only [basis,of_apply]
  split <;> simp [exponential_rate,Derivation.leibniz,diagonal_value,entry_first,e]

end
end Theory.EinsteinGeometry.Realization
