import FromAxioms.QuantumField
import FromAxioms.Unruh

/-!
# Counting quanta after a Bogoliubov change of modes

In the polynomial Fock model the vacuum is the constant polynomial 1. Projection
onto the vacuum reads the coefficient of the constant monomial. We compute this
coefficient for the mixed number operator, with real coefficients as in `Unruh`.
The calculation uses the algebraic creation and annihilation operations. Identifying
the modes with the field along an accelerated worldline is a separate physical step.
-/

namespace FromAxioms.ModeCount

open QuantumField MvPolynomial Real

noncomputable section

variable {M : Type*}

/-- Mix the lowering operation at i with creation at j. -/
def lower (i j : M) (α β : ℝ) : Module.End ℂ (Fock M) :=
  (α : ℂ) • fockLower i + (β : ℂ) • fockRaise j

/-- The corresponding raising operation for real coefficients. -/
def raise (i j : M) (α β : ℝ) : Module.End ℂ (Fock M) :=
  (β : ℂ) • fockLower j + (α : ℂ) • fockRaise i

/-- The normalization of the coefficients gives the oscillator commutator. -/
theorem canonical (i j : M) (α β : ℝ) (h : α ^ 2 - β ^ 2 = 1) :
    lower i j α β * raise i j α β - raise i j α β * lower i j α β = 1 := by
  classical
  have hc : (α : ℂ) * α - (β : ℂ) * β = 1 := by
    exact_mod_cast (show α * α - β * β = 1 by simpa only [sq] using h)
  refine (commutator_of_combinations (fockLower i) (fockRaise j) (fockLower j)
    (fockRaise i) α β β α).trans ?_
  rw [fockLower_comm i j, fockRaise_comm j i,
    sub_self, sub_self, fock_commutator i i, fock_commutator j j,
    if_pos rfl, if_pos rfl, smul_zero, smul_zero, zero_add, add_zero, ← sub_smul, hc, one_smul]

/-- The algebraic vacuum expectation of the number operator. -/
def occupation (i j : M) (α β : ℝ) : ℂ :=
  constantCoeff ((raise i j α β * lower i j α β) 1)

/-- Only lowering the quantum just created in mode j contributes a constant. -/
theorem vacuum_count (i j : M) (α β : ℝ) : occupation i j α β = (β : ℂ) ^ 2 := by
  rw [occupation, Module.End.mul_apply, lower, LinearMap.add_apply, LinearMap.smul_apply,
    fockLower_one, smul_zero, zero_add, LinearMap.smul_apply, map_smul,
    fockRaise_apply, mul_one, raise, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, fockLower_apply, pderiv_X_self, fockRaise_apply]
  simp [constantCoeff_smul, sq]

/-- Apply the same thermal ratio as the horizon calculation to the actual Fock count. -/
theorem planck_count (i j : M) (α β ω a : ℝ) (ha : 0 < a) (hω : 0 < ω)
    (hn : α ^ 2 - β ^ 2 = 1) (hr : β ^ 2 = Real.exp (-(2 * π * ω / a)) * α ^ 2) :
    (occupation i j α β).re = 1 / (Real.exp (2 * π * ω / a) - 1) := by
  rw [vacuum_count, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Unruh.planck_from_bogoliubov α β ω a ha hω hn hr

/-- With principal-branch mode amplitudes the ratio follows by continuation.
Only the common normalization and the form of the modes are supplied. -/
theorem count_from_modes (i j : M) (x μ N : ℝ) (hx : 0 < x) (hμ : 0 < μ)
    (hn : (N * ‖(x : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2
      - (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖) ^ 2 = 1) :
    (occupation i j (N * ‖(x : ℂ) ^ (Complex.I * (μ : ℂ))‖)
      (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖)).re =
        1 / (Real.exp (2 * π * μ) - 1) := by
  rw [vacuum_count, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Unruh.planck_from_modes x μ N hx hμ hn

/-- For any positive frequency and acceleration such a pair of operations exists. -/
theorem thermal_modes_exist (i j : M) (ω a : ℝ) (ha : 0 < a) (hω : 0 < ω) :
    ∃ α β : ℝ, (lower i j α β * raise i j α β - raise i j α β * lower i j α β = 1) ∧
      (occupation i j α β).re = 1 / (Real.exp (2 * π * ω / a) - 1) := by
  obtain ⟨α, β, _, _, hn, hr⟩ := Unruh.bogoliubov_exists ω a ha hω
  exact ⟨α, β, canonical i j α β hn, planck_count i j α β ω a ha hω hn hr⟩

end

end FromAxioms.ModeCount
