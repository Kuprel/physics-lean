import FromAxioms.NullPointSplit

/-!
# Normal ordered symbols on exponential vectors

Divide the Weyl matrix element by the vacuum matrix element before
taking the two derivatives. The contraction and the Weyl phase both
cancel. The remaining product has one creation and one annihilation
contribution in each slot.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open WeylConstruction

theorem group (C : Cut) (a b : One) (w : One) :
    C.W a (C.W b (C.coherent w)) =
      phase Cut.form a b • C.W (a+b) (C.coherent w) := by
  have e (u y : One) : C.W u (C.coherent y) =
      phase Cut.form u y • C.coherent (u+y) := (C.weyl_exists u).choose_spec _
  rw [e,map_smul,e,e,smul_smul,smul_smul,cocycle,add_assoc]

theorem one_matrix (C : Cut) (x v w : One) :
    ⟪C.coherent v,C.W x (C.coherent w)⟫_ℂ =
      exp (-⟪x,x⟫_ℂ/2) * ⟪C.coherent v,C.coherent w⟫_ℂ *
        exp (⟪v,x⟫_ℂ-⟪x,w⟫_ℂ) := by
  rw [show C.W x (C.coherent w) = phase Cut.form x w • C.coherent (x+w) from
    (C.weyl_exists x).choose_spec _,inner_smul_right,C.coherent_inner,C.coherent_inner,
    phase,← exp_add,← exp_add,← exp_add]
  change exp ((⟪w,x⟫_ℂ-⟪x,w⟫_ℂ)/2 + _) = _
  simp only [inner_add_left,inner_add_right]
  congr 1
  ring

def linearSymbol (e v w : One) := ⟪v,e⟫_ℂ + ⟪e,w⟫_ℂ

theorem product_matrix (C : Cut) (e f v w : One) (r b : ℝ) :
    product (field C e) (field C f) r b (C.coherent v) (C.coherent w) /
      product (field C e) (field C f) r b (C.coherent 0) (C.coherent 0) =
    ⟪C.coherent v,C.coherent w⟫_ℂ * exp (I*r*linearSymbol e v w) *
      exp (I*b*linearSymbol f v w) := by
  apply (div_eq_iff (vacuum_ne C e f r b)).mpr
  simp only [product,field,group,inner_smul_right,one_matrix,inner_zero_left,
    inner_zero_right,sub_zero,exp_zero,mul_one]
  have k : ⟪C.coherent 0,C.coherent 0⟫_ℂ = 1 := by rw [C.coherent_inner]; simp
  rw [k,mul_one]
  rw [show ⟪v,(I*r) • e + (I*b) • f⟫_ℂ - ⟪(I*r) • e + (I*b) • f,w⟫_ℂ =
    I*r*linearSymbol e v w + I*b*linearSymbol f v w by
      simp only [linearSymbol,inner_add_right,inner_add_left,inner_smul_right,inner_smul_left,
        map_mul,conj_I,conj_ofReal]
      ring,exp_add]
  ring

theorem phase_deriv (c u : ℂ) :
    HasDerivAt (fun b : ℝ => (c * exp (I*b*u)).re) (c * (I*u)).re 0 := by
  have e : HasDerivAt (fun b : ℂ => c * exp (I*b*u)) (c * (I*u)) ((0:ℝ):ℂ) := by
    simpa using (((((hasDerivAt_id' ((0:ℝ):ℂ)).const_mul I).mul_const u).cexp).const_mul c)
  exact e.real_of_complex

theorem mixed_deriv (c u v : ℂ) :
    HasDerivAt (fun r : ℝ => deriv
      (fun b : ℝ => (c * exp (I*r*u) * exp (I*b*v)).re) 0)
        (-(c*u*v)).re 0 := by
  simp_rw [(phase_deriv _ _).deriv]
  have h : -(c*u*v) = c*(I*v)*(I*u) := by linear_combination -c*u*v*I_sq
  rw [h]
  simpa only [show ∀ r : ℝ, c * exp (I*r*u) * (I*v) = c*(I*v)*exp (I*r*u) from
    fun _ => by ring] using phase_deriv (c*(I*v)) u

def matrixNormal (C : Cut) (e f v w : One) :=
  -deriv (fun r => deriv (fun b =>
    (product (field C e) (field C f) r b (C.coherent v) (C.coherent w) /
      product (field C e) (field C f) r b (C.coherent 0) (C.coherent 0)).re) 0) 0

theorem matrix_symbol (C : Cut) (e f v w : One) :
    matrixNormal C e f v w =
      (⟪C.coherent v,C.coherent w⟫_ℂ * linearSymbol e v w * linearSymbol f v w).re := by
  simp only [matrixNormal,product_matrix]
  rw [(mixed_deriv _ _ _).deriv,neg_re,neg_neg]

theorem normal_coherent (C : Cut) (e f v : One) :
    normal (C.coherent v) (field C e) (field C f) =
      (2 * (⟪e,v⟫_ℂ).re) * (2 * (⟪f,v⟫_ℂ).re) := by
  change matrixNormal C e f v v = _
  have k : ⟪C.coherent v,C.coherent v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,C.coherent_norm]
    simp
  have a (y : One) : linearSymbol y v v = ↑(2 * (⟪y,v⟫_ℂ).re) := by
    rw [linearSymbol,← inner_conj_symm v y,add_comm,add_conj]
  rw [matrix_symbol,k,one_mul,a,a,← ofReal_mul,ofReal_re]

theorem twice_coherent (C : Cut) (e f v : One) :
    Twice (C.coherent v) (field C e) (field C f) := by
  unfold Twice characteristic
  simp only [product_matrix]
  exact ⟨fun r => (phase_deriv _ _).differentiableAt,(mixed_deriv _ _ _).differentiableAt⟩

end
end FromAxioms.NullStress
