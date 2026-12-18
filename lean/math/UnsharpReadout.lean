import math.UnsharpLaboratory
import math.ReconstructionObstruction

/-!
# Joint records in the noisy laboratory

An outcome that can occur on one preparation can occur on every
preparation. Conditioning proves this for joint local records, including
correlated states. Grouping any subset of a finite record preserves the
same property for both the yes and the no outcomes.
-/
namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateCount
open JointOutcomes

variable {n a b : ℕ} {ι : Type*} [Fintype ι]

/-- A zero probability for a nonnegative sum persists when each
summand has the same support for every preparation. -/
theorem zero_sum {x y : ι → ℝ} (pos : ∀ i, 0 ≤ x i)
    (same : ∀ i, x i = 0 → y i = 0) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i * x i = 0) : ∑ i, p i * y i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => p i * x i) (fun i _ => mul_nonneg (hp i) (pos i))).mp h
  apply Finset.sum_eq_zero
  intro i hi
  exact mul_eq_zero.mpr ((mul_eq_zero.mp (hz i hi)).imp_right (same i))

variable {ha : 1 ≤ a} {hb : 1 ≤ b}

section Detector
open scoped ComplexOrder

variable [DecidableEq ι]

/-- An actual n-outcome record at every positive size. With probability
t the device reports an independent uniform outcome. Otherwise it
reports the result of a basis measurement. -/
def detector (e : ι ≃ Fin n) (t : ℝ) :
    Space n →ₗ[ℝ] Matrix ι ι ℂ :=
  (1-t) • chart e + (MatrixLabs.tests n).total.smulRight
    ((t / n) • (1 : Matrix ι ι ℂ))
end Detector
end
end Theory.UnsharpLaboratory
