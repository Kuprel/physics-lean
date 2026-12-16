import FromAxioms.SpacelikeModes
import FromAxioms.Forces

/-!
# Free Maxwell modes in two-spinor coordinates

Write a future null momentum as P = z z†. The self-dual field strength
is the symmetric spinor z zᵀ. The other chirality is its complex conjugate.
The source-free equations in this notation are P^{AA'} F_{AB} = 0 and
its conjugate. The adjugate raises the indices and reverses their order.
-/
namespace FromAxioms.MaxwellModes
noncomputable section
open Matrix SpinFrame SpinLift
open scoped ComplexConjugate

abbrev Column := Fin 2 → ℂ

def momentum (z : Column) : Mat := vecMulVec z (star z)
def strength (z : Column) : Mat := vecMulVec z z

theorem symmetric (z : Column) : (strength z)ᵀ = strength z := by
  ext i j
  exact mul_comm _ _

theorem nonzero {z : Column} (hz : z ≠ 0) : strength z ≠ 0 := by
  intro h
  apply hz
  funext i
  have hi : z i * z i = 0 := congrFun (congrFun h i) i
  exact mul_self_eq_zero.mp hi

theorem maxwell (z : Column) : (momentum z).adjugate * strength z = 0 := by
  rw [strength, mul_vecMulVec]
  have h : (momentum z).adjugate *ᵥ z = 0 := by
    ext i
    fin_cases i <;> simp [momentum, adjugate_fin_two, mulVec, dotProduct,
      Fin.sum_univ_two, vecMulVec] <;> ring
  rw [h]
  simp

theorem conjugate_maxwell (z : Column) :
    (momentum (star z)).adjugate * strength (star z) = 0 := maxwell _

theorem transport (A : Spinor) {p : Four} {z : Column} (hp : pack p = momentum z) :
    pack (matrix A *ᵥ p) = momentum (mat A *ᵥ z) := by
  rw [SpinFrame.covariance, hp, momentum, momentum, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem covariance (A : Spinor) (z : Column) :
    strength (mat A *ᵥ z) = mat A * strength z * (mat A)ᵀ := by
  rw [strength, strength, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- Translation and Lorentz covariance of a positive frequency mode. -/
def mode (p : Wigner.Shell 0) (z : Column) (x : Four) :=
  SpinWave.phase x p • strength z

theorem mode_covariant (A : Spinor) (p : Wigner.Shell 0) (z : Column) (x : Four) :
    mode (A • p) (mat A *ᵥ z) (matrix A *ᵥ x) =
      mat A * mode p z x * (mat A)ᵀ := by
  rw [mode, mode, MassiveModes.scalar_covariant, covariance, Matrix.mul_smul, Matrix.smul_mul]

def north : Column := ![1, 0]

theorem rotation (a b t : ℝ) :
    mat (SpinLittle.move a b t).1 *ᵥ north =
      Complex.exp (-(t / 2 : ℝ) * Complex.I) • north := by
  change mat (shear a b * rot t) *ᵥ north = _
  rw [mat_mul, ← mulVec_mulVec, mat_rot]
  ext i
  fin_cases i <;> simp [north, shear, mat, Qubit.U, mulVec, dotProduct, Fin.sum_univ_two]

/-- Little-group translations act trivially. The two rotation weights are
opposites with absolute value one. -/
theorem helicities (a b t : ℝ) :
    let z := mat (SpinLittle.move a b t).1 *ᵥ north
    strength z = Complex.exp (-t * Complex.I) • strength north ∧
    strength (star z) = Complex.exp (t * Complex.I) • strength (star north) := by
  dsimp only
  rw [rotation, star_smul]
  constructor
  · rw [strength, strength, smul_vecMulVec, vecMulVec_smul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [strength, strength, smul_vecMulVec, vecMulVec_smul, smul_smul, Complex.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp [map_ofNat]
    ring


theorem translated (A : Spinor) (p : Wigner.Shell 0) (z : Column) (a x : Four) :
    mode (A • p) (mat A *ᵥ z) (a + matrix A *ᵥ x) =
      SpinWave.phase a (A • p) • (mat A * mode p z x * (mat A)ᵀ) := by
  rw [mode, SpinWave.phase_law, inv_smul_smul, mul_smul, covariance, mode,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Every momentum on the future massless shell has a nonzero mode. -/
theorem on_shell (p : Wigner.Shell 0) :
    ∃ z, pack p.momentum = momentum z ∧ strength z ≠ 0 ∧
      (pack p.momentum).adjugate * strength z = 0 := by
  let z₀ : Column := ![(Real.sqrt 2 : ℂ), 0]
  have h : pack Wigner.lightRay.momentum = momentum z₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Wigner.lightRay,Gauge.q,pack,momentum,z₀,vecMulVec,← sq]
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨A, rfl⟩ := SpinOrbit.massless p
  have e : pack (A • Wigner.lightRay).momentum = momentum (mat A *ᵥ z₀) := transport A h
  rw [e]
  refine ⟨_, rfl, nonzero ?_, maxwell _⟩
  intro hz
  have zero := congrArg (fun z => mat A⁻¹ *ᵥ z) hz
  simp only [mulVec_zero] at zero
  rw [mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one, one_mulVec] at zero
  have := congrFun zero 0
  norm_num [z₀] at this

/-- The two spinor parts of the Fourier curl, with the common factor i
suppressed. For a transverse potential these are symmetric. -/
def ε : Mat := !![0,1;-1,0]
def left (P A : Mat) := A * ε * Pᵀ
def right (P A : Mat) := Aᵀ * ε * P

theorem potential (z q : Column) (h : q 0 * star (z 1) - q 1 * star (z 0) = 1) :
    left (momentum z) (vecMulVec z q) = strength z ∧
    right (momentum z) (vecMulVec z q) = 0 := by
  constructor
  · ext i j
    simp [left, momentum, strength, ε, mul_apply, vecMulVec, Fin.sum_univ_two]
    simp only [Complex.star_def] at h
    linear_combination z i * z j * h
  · ext i j
    simp [right, momentum, ε, mul_apply, vecMulVec, Fin.sum_univ_two]
    ring

theorem potential_exists {z : Column} (hz : z ≠ 0) :
    ∃ A, left (momentum z) A = strength z ∧ right (momentum z) A = 0 := by
  by_cases h : z 0 = 0
  · have h' : z 1 ≠ 0 := by
      intro h1
      exact hz (by ext i; fin_cases i <;> assumption)
    exact ⟨_, potential z ![(star (z 1))⁻¹,0] (by simp [h'])⟩
  · exact ⟨_, potential z ![0,-(star (z 0))⁻¹] (by simp [h])⟩

theorem gauge (z : Column) (A : Mat) (c : ℂ) :
    left (momentum z) (A + c • momentum z) = left (momentum z) A ∧
    right (momentum z) (A + c • momentum z) = right (momentum z) A := by
  constructor <;> ext i j <;>
    simp [left, right, momentum, ε, mul_apply, vecMulVec, Fin.sum_univ_two] <;> ring

/-- Minus twice the Minkowski contraction, extended to complex currents. -/
def pairing (J A : Mat) := (J.adjugate * A).trace

theorem contraction (j a : Four) :
    pairing (pack j) (pack a) = -2 * (Forces.kdot j a : ℂ) := by
  simp [pairing,pack,adjugate_fin_two,trace,Fin.sum_univ_two,
    Forces.kdot,Fin.sum_univ_four,Forces.sgn_0,Forces.sgn_1,Forces.sgn_2,Forces.sgn_3]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem current (J P A : Mat) (c : ℂ) (h : pairing J P = 0) :
    pairing J (A + c • P) = pairing J A := by
  unfold pairing at *
  rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, h, smul_zero, add_zero]

open MeasureTheory in
theorem test_current {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J P A : X → Mat) (c : X → ℂ) (h : ∀ᵐ x ∂μ, pairing (J x) (P x) = 0) :
    (∫ x, pairing (J x) (A x + c x • P x) ∂μ) = ∫ x, pairing (J x) (A x) ∂μ :=
  integral_congr_ae (h.mono fun _ hx => current _ _ _ _ hx)

end
end FromAxioms.MaxwellModes
