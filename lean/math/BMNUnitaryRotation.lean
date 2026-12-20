import math.BMNModesMixing
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Orthogonal changes of basis and their first derivative
-/
namespace Theory.PlaneWave.Comparison
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology Modes
open scoped Matrix.Norms.Operator
open NormedSpace (exp)
variable {M : ℕ}

def rotate (X : Operator M) (z : ℝ) := exp (z • X)

theorem rotation_unitary {X : Operator M} (h : X ∈ skewAdjoint (Operator M)) (z : ℝ) :
    rotate X z ∈ unitary (Operator M) := by
  rw [Unitary.mem_iff,rotate,NormedSpace.star_exp,star_smul,star_trivial,
    skewAdjoint.mem_iff.mp h,smul_neg,← Matrix.exp_add_of_commute _ _ (Commute.refl (z • X)).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (z • X)).neg_right,neg_add_cancel,add_neg_cancel,
    NormedSpace.exp_zero]
  exact ⟨rfl,rfl⟩

theorem rotation_star {X : Operator M} (h : X ∈ skewAdjoint (Operator M)) (z : ℝ) :
    star (rotate X z) = rotate (-X) z := by
  rw [skewAdjoint.mem_iff] at h
  rw [rotate,rotate,NormedSpace.star_exp,star_smul,star_trivial,h]

@[simp] theorem rotation_zero (X : Operator M) : rotate X 0 = 1 := by
  simp [rotate]

theorem rotation_deriv (X : Operator M) : HasDerivAt (rotate X) X 0 := by
  simpa [rotate] using! hasDerivAt_exp_smul_const X (0:ℝ)

theorem hamiltonian_deriv (M : ℕ) (g : ℝ) :
    HasDerivAt (hamiltonian M g) (scattering M g) 0 := by
  simpa only [one_smul] using!
    (((hasDerivAt_id' (0:ℝ)).smul_const (scattering M g)).const_add (free M g))

def changed (g : ℝ) (X : Operator M) (z : ℝ) :=
  star (rotate X z) * hamiltonian M g z * rotate X z

@[simp] theorem changed_zero (g : ℝ) (X : Operator M) :
    changed g X 0 = free M g := by
  simp [changed,hamiltonian]

theorem changed_deriv (g : ℝ) {X : Operator M} (h : X ∈ skewAdjoint (Operator M)) :
    HasDerivAt (changed g X) (scattering M g + (free M g * X - X * free M g)) 0 := by
  have a : changed g X = fun z => rotate (-X) z * hamiltonian M g z * rotate X z := by
    funext z
    rw [changed,rotation_star h]
  rw [a]
  refine (((rotation_deriv (-X)).fun_mul (hamiltonian_deriv M g)).fun_mul
    (rotation_deriv X)).congr_deriv ?_
  simp only [rotation_zero,hamiltonian,zero_smul,add_zero,one_mul,mul_one,neg_mul]
  abel

theorem inverse_charge :
    Tendsto (fun J : ℕ => (J:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
  (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
    (nhdsWithin_mono 0 (fun _ h => ne_of_gt h))

theorem inverse_rate {f : ℝ → Operator M} {A : Operator M} (h : HasDerivAt f A 0) :
    Tendsto (fun J : ℕ => (J:ℝ) • (f (J:ℝ)⁻¹ - f 0)) atTop (𝓝 A) := by
  simpa only [Function.comp_def,inv_inv,zero_add] using!
    (hasDerivAt_iff_tendsto_slope_zero.mp h).comp inverse_charge

end
end Theory.PlaneWave.Comparison
