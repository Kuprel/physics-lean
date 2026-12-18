import math.EinsteinJetFrame

/-!
# A global Lorentzian metric with the given Taylor coefficients

With E the invertible smooth triangular matrix, take EᵀηE. The first
derivatives of E vanish at the origin. In the second and third
derivatives of the product every mixed term therefore vanishes there.
-/
namespace Theory.EinsteinGeometry.Realization
noncomputable section
open Matrix Curvature FirstOrderAction Lovelock

def signs : Mat 4 F := diagonal fun i => scalar (sign i)

theorem signs_square : signs * signs = 1 := by
  rw [signs,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  rw [← map_mul,sign_sq,map_one]

variable (q : Lovelock.Jet) (r : Idx → Lovelock.Jet)

def metric := (basis q r)ᵀ * signs * basis q r

theorem metric_unit : IsUnit (metric q r) :=
  (((Matrix.isUnit_transpose _).mpr (basis_unit q r)).mul
    (isUnit_iff_exists_inv.mpr ⟨_,signs_square⟩)).mul (basis_unit q r)

theorem symmetric : (metric q r)ᵀ = metric q r := by
  rw [metric,transpose_mul,transpose_mul,transpose_transpose,signs,
    diagonal_transpose,Matrix.mul_assoc]

def realizing : Patch 4 F :=
  smooth (metric q r) (metric q r)⁻¹ (symmetric q r)
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (metric_unit q r)))

theorem metric_entry (a b : Idx) :
    metric q r a b = ∑ i, sign i • (basis q r i a * basis q r i b) := by
  rw [metric,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signs,Matrix.mul_diagonal,transpose_apply,Algebra.smul_def]
  unfold scalar
  ring

theorem normal : NormalAt (realizing q r) atZero where
  metric a b := by
    change atZero (metric q r a b) = _
    simp [metric_entry,map_sum,basis_zero,mul_ite,eta]
    split <;> simp_all [eq_comm]
  stationary i a b := by
    change atZero (D i (metric q r a b)) = _
    simp [metric_entry,map_sum,Derivation.map_smul,Derivation.leibniz,basis_first]

theorem metric_second (a b i j : Idx) :
    atZero (D i (D j (metric q r a b))) = q.val a b i j := by
  simp [metric_entry,map_sum,Derivation.map_smul,Derivation.leibniz,basis_first,basis_second,
    basis_zero,ite_mul,mul_ite,Finset.sum_add_distrib]
  rw [q.property.1 b a i j,← mul_assoc,← mul_assoc,← add_mul,weight_id,one_mul]

theorem metric_third (hr : Third r) (a b i j k : Idx) :
    atZero (D k (D i (D j (metric q r a b)))) = (r k).val a b i j := by
  simp [metric_entry,map_sum,Derivation.map_smul,Derivation.leibniz,basis_first,basis_third q r hr,
    basis_zero,ite_mul,mul_ite,Finset.sum_add_distrib]
  rw [(r k).property.1 b a i j,← mul_assoc,← mul_assoc,← add_mul,weight_id,one_mul]

theorem realize_second : jetAt (realizing q r) atZero = q := by
  ext a b i j
  exact metric_second q r a b i j

theorem realize_third (hr : Third r) : thirdAt (realizing q r) atZero = r := by
  funext k
  ext a b i j
  exact metric_third q r hr a b i j k

theorem signature (x : Lovelock.V) :
    ∃ E : Null.Form 3, Null.Frame ((point x).mapMatrix (realizing q r).g) E := by
  obtain ⟨U,hu⟩ := isUnit_iff_exists_inv.mp (basis_unit q r)
  have e : Uᵀ * metric q r * U = signs := by
    rw [metric,Matrix.mul_assoc, Matrix.mul_assoc _ (basis q r) U,hu,mul_one,
      ← Matrix.mul_assoc,← transpose_mul,hu,transpose_one,one_mul]
  refine ⟨(point x).mapMatrix U,?_⟩
  have h := congrArg (point x).mapMatrix e
  simp only [map_mul] at h
  have s : (point x).mapMatrix signs = Null.metric 3 := by
    ext i j
    simp only [signs,Null.metric,diagonal_apply,AlgHom.mapMatrix_apply,Matrix.map_apply,
      apply_ite (point x),map_zero]
    rfl
  exact h.trans s

/-- Every admissible pair occurs, with the standard partial
derivatives on all of real four-space and the required signature
at every point. -/
theorem realization_iff :
    Third r ↔ ∃ P : Patch 4 F, P.δ = D ∧
      (∀ x, ∃ E : Null.Form 3, Null.Frame ((point x).mapMatrix P.g) E) ∧
      NormalAt P atZero ∧ jetAt P atZero = q ∧ thirdAt P atZero = r := by
  constructor
  · intro h
    exact ⟨realizing q r,rfl,signature q r,normal q r,realize_second q r,realize_third q r h⟩
  · rintro ⟨P,_,_,_,_,e⟩
    rw [← e]
    exact third_symmetry P atZero

end
end Theory.EinsteinGeometry.Realization
