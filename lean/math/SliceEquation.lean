import math.SliceEnergy

/-!
# Interacting second moments in the dual energy norm

Test the two point equation with the free solution for the signed
source. The cubic remainder need only be bounded in the lattice L²
norm in its first variable, uniformly in the second.
-/
namespace Theory.SliceEquation
open QuarticLattice Finset Matrix SliceEnergy
open MassiveGreen (green nonneg spacing_pos)
open SmearFourth (E)
open PositiveSmear (w wp D)
open TorusDecay (u W envelope)
open PolynomialComparison (X form)
noncomputable section
variable {n : ℕ} {t : ℝ}

def R (t : ℝ) (i j : Site n) := UniformClustering.remainder 1 t (w n) wp i j

def solve (f : Site n → ℝ) := f ᵥ* (precision n 1)⁻¹

theorem solve_eq (f : Site n → ℝ) : solve f ᵥ* precision n 1 = f := by
  rw [solve, vecMul_vecMul, nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (QuarticLattice.positive n zero_lt_one).det_pos.ne'), vecMul_one]

theorem pair (f : Site n → ℝ) : f ⬝ᵥ solve f = energy (solve f) := by
  rw [← matrix, Matrix.dotProduct_mulVec, solve_eq]

variable {f : Site n → ℝ} {a : ℝ}

theorem solution (ha : 0 ≤ a) (h : Dual f a) : energy (solve f) ≤ a := by
  have e := h (solve f)
  rw [pair, sq] at e
  rcases (energy_nonneg (solve f)).eq_or_lt with p|p
  · exact p ▸ ha
  exact le_of_mul_le_mul_right e p

end
end Theory.SliceEquation
