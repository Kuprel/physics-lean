import math.TraceDistance
import math.QuantumChannels

/-!
# Functions of a finite Hermitian matrix

The values at zero are chosen explicitly. The support projection, inverse
square root on the support and positive spectral test use this same calculus.
-/
noncomputable section
namespace Theory.SpectralTests
open Matrix TraceDistance StrongSubadditivity
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

def spec (h : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary (diagR (f ∘ h.eigenvalues))

theorem spec_eq_cfc (h : A.IsHermitian) (f : ℝ → ℝ) : spec h f = cfc f A := by
  rw [h.cfc_eq]; rfl

theorem spec_eq (h : A.IsHermitian) (f g : ℝ → ℝ) :
    spec h f = spec h g ↔ ∀ i, f (h.eigenvalues i) = g (h.eigenvalues i) := by
  unfold spec
  rw [EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro he i
    simpa only [diagR,diagonal_apply_eq,Function.comp_apply,Complex.ofReal_inj] using
      congrArg (fun X => X i i) he
  · intro he
    simp only [diagR,show f ∘ h.eigenvalues = g ∘ h.eigenvalues from funext he]

theorem spec_id (h : A.IsHermitian) : spec h (fun x => x) = A :=
  h.spectral_theorem.symm

theorem spec_one (h : A.IsHermitian) : spec h (fun _ => 1) = 1 := by
  simp [spec,diagR]

theorem spec_zero (h : A.IsHermitian) : spec h (fun _ => 0) = 0 := by
  simp [spec,diagR]

theorem spec_mul (h : A.IsHermitian) (f g : ℝ → ℝ) :
    spec h f * spec h g = spec h (fun x => f x * g x) := by
  rw [spec,spec,spec,← map_mul]
  simp only [diagR,diagonal_mul_diagonal,Function.comp_apply,Complex.ofReal_mul]

theorem spec_sub (h : A.IsHermitian) (f g : ℝ → ℝ) :
    spec h f - spec h g = spec h (fun x => f x - g x) := by
  rw [spec,spec,spec,← map_sub]
  simp only [diagR,diagonal_sub,Function.comp_apply,Complex.ofReal_sub]

theorem spec_smul (h : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    c • spec h f = spec h (fun x => c * f x) := by
  rw [spec_eq_cfc,spec_eq_cfc]
  refine (cfc_const_mul c f A ?_).symm
  rw [h.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn _

theorem spec_hermitian (h : A.IsHermitian) (f : ℝ → ℝ) : (spec h f)ᴴ = spec h f := by
  rw [spec_eq_cfc]
  exact (cfc_predicate f A : IsSelfAdjoint (cfc f A))

theorem spec_pos (h : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (h.eigenvalues i)) :
    (spec h f).PosSemidef :=
  (real_diagonal_pos (p := f ∘ h.eigenvalues) hf).mul_mul_conjTranspose_same
    h.eigenvectorUnitary.val

theorem spec_trace (h : A.IsHermitian) (f : ℝ → ℝ) :
    (spec h f).trace.re = ∑ i, f (h.eigenvalues i) := by
  rw [spec,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,
    one_mul,diagR,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re,Function.comp_apply]

theorem spec_expectation (h : A.IsHermitian) (f : ℝ → ℝ) (E : Matrix n n ℂ) :
    (spec h f * E).trace.re =
      ∑ i, f (h.eigenvalues i) * readIn h.eigenvectorUnitary E i := by
  rw [spec,Unitary.conjStarAlgAut_apply,Matrix.mul_assoc,Matrix.mul_assoc,
    trace_mul_comm h.eigenvectorUnitary.val, Matrix.mul_assoc,
    Matrix.trace,Complex.re_sum]
  simp only [readIn,diag_apply,diagR,diagonal_mul,Complex.re_ofReal_mul,
    Function.comp_apply,Matrix.mul_assoc]

def mask (x : ℝ) : ℝ := if 0 < x then 1 else 0

def positiveTest (h : A.IsHermitian) := spec h mask

theorem is_test (h : A.IsHermitian) :
    (positiveTest h).PosSemidef ∧ (1 - positiveTest h).PosSemidef ∧
    positiveTest h * positiveTest h = positiveTest h := by
  unfold positiveTest
  refine ⟨spec_pos h (fun i => by unfold mask; split <;> norm_num),?_,?_⟩
  · rw [← spec_one h,spec_sub]
    apply spec_pos
    intro i; unfold mask; split <;> norm_num
  · rw [spec_mul,spec_eq]
    intro i; unfold mask; split <;> norm_num

theorem support_mul (h : A.PosSemidef) : positiveTest h.isHermitian * A = A := by
  have he : spec h.isHermitian mask * spec h.isHermitian (fun x => x) =
      spec h.isHermitian (fun x => x) := by
    rw [spec_mul,spec_eq]
    intro i
    rcases (h.eigenvalues_nonneg i).eq_or_lt with hz | hp
    · simp [← hz]
    · simp [mask,hp]
  rw [spec_id] at he
  exact he

theorem support_factor (h : A.PosSemidef) :
    spec h.isHermitian (fun x => x⁻¹) * A = positiveTest h.isHermitian := by
  have he : spec h.isHermitian (fun x => x⁻¹) * spec h.isHermitian (fun x => x) =
      spec h.isHermitian mask := by
    rw [spec_mul,spec_eq]
    intro i
    rcases (h.eigenvalues_nonneg i).eq_or_lt with hz | hp
    · simp [← hz,mask]
    · simp [mask,hp,hp.ne']
  rw [spec_id] at he
  exact he

end Theory.SpectralTests
