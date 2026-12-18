import math.PhotonLocality

/-!
# The weak Maxwell and wave equations on spacetime tests

Differentiate arbitrary test matrices in position space. In Fourier
coordinates the first-order operator multiplies on the right by the
raised momentum matrix. On either frequency sheet this is the factor
needed for the source-free equation. The wave equation follows directly
from the massless support. Both identities hold on the polynomial domain.
-/
namespace Theory.MaxwellReadings
noncomputable section
open SpinFrame MaxwellModes Matrix MeasureTheory LightKernel

namespace Differential

def raised (b : Bool) (i j : Fin 2) : Four →ₗ[ℝ] ℂ where
  toFun q := (packed b q).adjugate i j
  map_add' q r := by
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [packed,adjugate_fin_two] <;> ring
  map_smul' c q := by
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [packed,adjugate_fin_two,Complex.real_smul]

def applySymbol (L : Four →ₗ[ℝ] ℂ) (f : Scalar) : Scalar :=
  ∑ i, L (Pi.single i 1) • slope (direction i) f

theorem multiplier (L : Four →ₗ[ℝ] ℂ) (f : Scalar) (q : Four) :
    symbol (applySymbol L f) q = -Complex.I * symbol f q * L q := by
  rw [applySymbol,symbol_sum,linear_expansion L q,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symbol_smul,symbol_derivative]
  ring

/-- First-order spinor divergence in the dual test variables. -/
def first (f : Test) : Test := fun b i j => ∑ k, applySymbol (raised b k j) (f b i k)

theorem first_matrix (f : Test) (b : Bool) (q : Four) :
    testMatrix (first f) b q =
      (-Complex.I : ℂ) • (testMatrix f b q * (packed b q).adjugate) := by
  ext i j
  simp only [testMatrix,of_apply,first,symbol_sum,multiplier,Matrix.smul_apply,
    Matrix.mul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]
  rfl

theorem both_signs (f : Test) (b : Bool) (s : ℝ) (p : Point) :
    fourier f b s p = testMatrix f b (s • cone p) := by
  ext i j
  simp [fourier,testMatrix,symbol_integral,character,cone,smul_dotProduct]

theorem raised_scale (b : Bool) (s : ℝ) (q : Four) :
    (packed b (s • q)).adjugate = (s : ℂ) • (packed b q).adjugate := by
  ext i j
  have h := map_smul (raised b i j) s q
  rw [Complex.real_smul] at h
  exact h

theorem first_divergence (f : Test) : divergence (first f) := by
  intro b s _
  filter_upwards [chart_ae] with p hp
  refine ⟨(-Complex.I : ℂ) • ((s : ℂ) • testMatrix f b (s • cone p)),?_⟩
  rw [both_signs,first_matrix,raised_scale,packed_cone b hp,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]

/-- The d'Alembert operator with metric signature (−,+,+,+).
The signs of the two time derivatives in the dual directions cancel. -/
def second (f : Scalar) (i : Fin 4) : Scalar := slope (direction i) (slope (direction i) f)
def wave (f : Test) : Test := fun b i j =>
  -(second (f b i j) 0) + second (f b i j) 1 + second (f b i j) 2 + second (f b i j) 3

theorem wave_matrix (f : Test) (b : Bool) (q : Four) :
    testMatrix (wave f) b q = (-(Wigner.interval q : ℂ)) • testMatrix f b q := by
  have add (u v : Scalar) : symbol (u+v) q = symbol u q + symbol v q := by
    simp [symbol]
  have neg (u : Scalar) : symbol (-u) q = -symbol u q := by simp [symbol]
  ext i j
  simp only [testMatrix,of_apply,wave,add,neg,second,symbol_derivative,Wigner.interval,
    Matrix.smul_apply,smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem null (s : ℝ) {p : Point} (hp : p ∈ chart) : Wigner.interval (s • cone p) = 0 := by
  have h : Wigner.interval (cone p) = -(0:ℝ)^2 :=
    (MassiveModes.shell (chart_region hp) (SpinorPackets.angle p)).on_shell
  simp only [Wigner.interval,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination s^2 * h

theorem wave_divergence (f : Test) : divergence (wave f) := by
  intro b s _
  filter_upwards [chart_ae] with p hp
  refine ⟨0,?_⟩
  rw [both_signs,wave_matrix,null s hp,Complex.ofReal_zero,neg_zero,zero_smul,zero_mul]

theorem maxwell (f : Test) : strengthField photon (first f) = 0 :=
  photon_equations _ (first_divergence f)

theorem massless (f : Test) : strengthField photon (wave f) = 0 :=
  photon_equations _ (wave_divergence f)

end Differential

theorem hilbert_commutation (f k : realTests) (h : separated f k) :
    Commute (WightmanDomain.field (model photon) f) (WightmanDomain.field (model photon) k) :=
  (commute_domains_iff (pairing_eq rfl rfl) f k).mpr (spacelike_commutation h)

theorem hilbert_equation (f : realTests) (h : divergence f) :
    WightmanDomain.field (model photon) f = 0 :=
  field_zero (pairing_eq rfl rfl) f (photon_equations _ h)

end
end Theory.MaxwellReadings
