import math.Causality
import math.Helicity

/-!
# Spinor frames

Represent (t,x,y,z) by t times the identity plus the three Pauli matrices
weighted by x,y,z. Its determinant is minus the interval in our signature.
A complex matrix A of determinant one acts by X ↦ A X Aᴴ. The induced
real frame preserves time orientation and has determinant one. Its kernel
consists exactly of the two signs of the identity.
-/

namespace Theory.SpinFrame
open Matrix ComplexConjugate
open Complex (I)

noncomputable section

abbrev Spinor := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Four := Fin 4 → ℝ
abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ

/-- The Pauli coordinates for a four-vector. -/
def pack : Four →ₗ[ℝ] Mat where
  toFun p := !![(p 0 : ℂ) + p 3, (p 1 : ℂ) - p 2 * I;
                (p 1 : ℂ) + p 2 * I, (p 0 : ℂ) - p 3]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

def unpack : Mat →ₗ[ℝ] Four where
  toFun X := ![((X 0 0).re + (X 1 1).re)/2, (X 1 0).re, (X 1 0).im,
               ((X 0 0).re - (X 1 1).re)/2]
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r X := by ext i; fin_cases i <;> simp <;> ring

theorem hermitian (p : Four) : (pack p).IsHermitian := by
  show (pack p)ᴴ = pack p
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack]; ring

theorem unpack_pack (p : Four) : unpack (pack p) = p := by
  ext i
  fin_cases i <;> simp [unpack,pack]

theorem injective : Function.Injective pack :=
  Function.LeftInverse.injective unpack_pack

theorem pack_unpack {X : Mat} (h : X.IsHermitian) : pack (unpack X) = X := by
  have d (i : Fin 2) : ((X i i).re : ℂ) = X i i := Complex.conj_eq_iff_re.mp (h.apply i i)
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pack,unpack,d]; ring
  · have e : conj (X 1 0) = X 0 1 := h.apply 0 1
    change ((X 1 0).re : ℂ) - (X 1 0).im * I = X 0 1
    rw [← e]
    apply Complex.ext <;> simp
  · simp [pack,unpack,Complex.re_add_im]
  · simp [pack,unpack,d]; ring

theorem determinant (p : Four) : (pack p).det = -(Wigner.interval p : ℂ) := by
  simp [pack,det_fin_two,Wigner.interval]
  ring_nf
  simp only [Complex.I_sq]
  ring

def mat (A : Spinor) : Mat := A.1

theorem det_mat (A : Spinor) : (mat A).det = 1 := A.2
theorem mat_one : mat 1 = 1 := rfl
theorem mat_mul (A B : Spinor) : mat (A*B) = mat A * mat B := rfl
theorem mat_neg (A : Spinor) : mat (-A) = -mat A := rfl

theorem mat_injective : Function.Injective mat :=
  fun _ _ e => Subtype.ext e

def change (A : Spinor) : Four →ₗ[ℝ] Four where
  toFun p := unpack (mat A * pack p * (mat A)ᴴ)
  map_add' p q := by rw [map_add, mul_add, add_mul, map_add]
  map_smul' r p := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl

def matrix (A : Spinor) : Frame := LinearMap.toMatrix' (change A)

/-- Conjugation is the four-vector action in Pauli coordinates. -/
theorem covariance (A : Spinor) (p : Four) :
    pack (matrix A *ᵥ p) = mat A * pack p * (mat A)ᴴ := by
  rw [matrix, LinearMap.toMatrix'_mulVec]
  exact pack_unpack (isHermitian_mul_mul_conjTranspose _ (hermitian p))

theorem interval (A : Spinor) (p : Four) :
    Wigner.interval (matrix A *ᵥ p) = Wigner.interval p := by
  have h := congrArg Matrix.det (covariance A p)
  simpa only [det_mul,det_conjTranspose,det_mat,star_one,
    one_mul,mul_one,determinant,neg_inj,Complex.ofReal_inj] using h

theorem frame (A : Spinor) : Wigner.IsFrame (matrix A) :=
  Causality.isFrame_of_interval _ (interval A)

theorem matrix_one : matrix 1 = 1 := by
  apply Matrix.mulVec_injective
  funext p
  apply injective
  rw [covariance,mat_one,conjTranspose_one,one_mul,mul_one,one_mulVec]

theorem matrix_mul (A B : Spinor) : matrix (A * B) = matrix A * matrix B := by
  apply Matrix.mulVec_injective
  funext p
  apply injective
  rw [← mulVec_mulVec, covariance, covariance, covariance, mat_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem matrix_neg (A : Spinor) : matrix (-A) = matrix A := by
  apply Matrix.mulVec_injective
  funext p
  apply injective
  rw [covariance,covariance,mat_neg,conjTranspose_neg, neg_mul, neg_mul_neg]

theorem pack_time : pack (Pi.single 0 1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack]

open scoped ComplexOrder in
theorem future (A : Spinor) : 0 < matrix A 0 0 := by
  have nn (i : Fin 2) : 0 ≤ ((mat A * (mat A)ᴴ) i i).re :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (mat A)).diag_nonneg).1
  have e : matrix A 0 0 = unpack (mat A * (mat A)ᴴ) 0 := by
    have a := congrFun (congrArg unpack (covariance A (Pi.single 0 1))) 0
    rwa [unpack_pack, mulVec_single_one, Matrix.col_apply, pack_time, mul_one] at a
  have n : 0 ≤ matrix A 0 0 := by
    rw [e]
    exact div_nonneg (add_nonneg (nn 0) (nn 1)) (by norm_num)
  have h := congrFun (congrFun (frame A).row 0) 0
  rw [Wigner.row_entry, show Gauge.metric 0 0 = -1 by simp [Gauge.metric]] at h
  generalize matrix A 0 0 = a at h n ⊢
  generalize matrix A 0 1 = b at h
  generalize matrix A 0 2 = c at h
  generalize matrix A 0 3 = d at h
  nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The determinant is an abelian character on a perfect group. -/
theorem proper (A : Spinor) : (matrix A).det = 1 := by
  let d : Spinor →* ℝ := {
    toFun B := (matrix B).det
    map_one' := by rw [matrix_one,det_one]
    map_mul' := fun B C => by rw [matrix_mul, det_mul] }
  have h := Abelianization.commutator_subset_ker d.toHomUnits
  rw [Matrix.SL2.commutator_eq_top (by norm_num : (2 : ℂ) ≠ 0) (by norm_num)] at h
  exact congrArg Units.val (MonoidHom.mem_ker.mp (h (Subgroup.mem_top A)))

def project : Spinor →* Helicity.properFrames where
  toFun A := ⟨Wigner.mkFrame (matrix A) (frame A) (future A), proper A⟩
  map_one' := Subtype.ext (Wigner.toMatrix_injective matrix_one)
  map_mul' A B := Subtype.ext (Wigner.toMatrix_injective (matrix_mul A B))

theorem project_matrix (A : Spinor) :
    Wigner.toMatrix (project A : Wigner.timeKeeping) = matrix A := rfl

theorem project_neg (A : Spinor) : project (-A) = project A :=
  Subtype.ext (Wigner.toMatrix_injective (matrix_neg A))

/-- Acting trivially on time makes A unitary. Acting trivially on the
spatial axes then forces A to be scalar, and det A fixes its square. -/
theorem kernel {A : Spinor} (h : project A = 1) : A = 1 ∨ A = -1 := by
  have e : matrix A = 1 := by rw [← project_matrix,h]; rfl
  have fixes (p : Four) : mat A * pack p * (mat A)ᴴ = pack p := by
    rw [← covariance,e, one_mulVec]
  have uni := fixes (Pi.single 0 1)
  rw [pack_time,mul_one] at uni
  have commute (p : Four) : mat A * pack p = pack p * mat A := by
    have k := congrArg (· * mat A) (fixes p)
    rwa [Matrix.mul_assoc, mul_eq_one_comm.mp uni, mul_one] at k
  have z := commute ![0,0,0,1]
  have x := commute ![0,1,0,0]
  have h01 := congrFun (congrFun z 0) 1
  have h10 := congrFun (congrFun z 1) 0
  have h00 := congrFun (congrFun x 0) 1
  simp [pack, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00
  have h01 : mat A 0 1 = 0 := by linear_combination -(1:ℂ)/2 * h01
  have h10 : mat A 1 0 = 0 := by linear_combination (1:ℂ)/2 * h10
  have d := det_mat A
  rw [det_fin_two,h01,h10,h00] at d
  have sq : mat A 1 1 ^ 2 = (1:ℂ)^2 := by simpa [sq] using d
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos|neg
  · left
    apply mat_injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat_one,h00,h01,h10,pos]
  · right
    apply mat_injective
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat_neg,mat_one,h00,h01,h10,neg]

theorem fiber (A B : Spinor) : project A = project B ↔ A = B ∨ A = -B := by
  constructor
  · intro e
    have k : project (A * B⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
    rcases kernel k with pos|neg
    · exact Or.inl (mul_inv_eq_one.mp pos)
    · right
      rw [mul_inv_eq_iff_eq_mul.mp neg]
      apply mat_injective
      rw [mat_mul,mat_neg,mat_one,neg_mul,one_mul,mat_neg]
  · rintro (rfl|rfl)
    · rfl
    · exact project_neg _

end
end Theory.SpinFrame
