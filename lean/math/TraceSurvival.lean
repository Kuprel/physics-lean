import math.TraceScattering
import math.SqueezePulse

/-!
# A single resonant survival probability determines the rank

The incoming problem is solved separately on each side. A shared
nonzero pulse distinguishes all different ranks, even though the
vacuum probabilities at fixed strength both tend to zero.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open Squeezing Filter Topology

def survival (n : ℕ) (r : ℝ) := (Real.cosh r ^ adjointDim n)⁻¹

variable {n m : ℕ} {r : ℝ}

theorem survival_lt_one (h : 2 ≤ n) (hr : r ≠ 0) :
    0 < survival n r ∧ survival n r < 1 := by
  have hd := dim_min h
  have hp : 1 < Real.cosh r ^ adjointDim n :=
    one_lt_pow₀ (Real.one_lt_cosh.mpr hr) (by omega)
  exact ⟨inv_pos.mpr (zero_lt_one.trans hp), inv_lt_one_of_one_lt₀ hp⟩

theorem survival_strict (h : 2 ≤ n) (hn : n < m) (hr : r ≠ 0) :
    survival m r < survival n r := by
  have he : n^2 < m^2 := Nat.pow_lt_pow_left hn (by decide)
  have hp := dim_min h
  have hd : adjointDim n < adjointDim m := by unfold adjointDim at *; omega
  exact (inv_lt_inv₀ (pow_pos (Real.cosh_pos _) _) (pow_pos (Real.cosh_pos _) _)).mpr
    (pow_lt_pow_right₀ (Real.one_lt_cosh.mpr hr) hd)

theorem survival_limit (hr : r ≠ 0) : Tendsto (fun k => survival k r) atTop (𝓝 0) := by
  have hd : Tendsto adjointDim atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+1)] with i hi
    unfold adjointDim
    have : i ≤ i^2 := Nat.le_self_pow (by decide) i
    omega
  exact ((tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_cosh.mpr hr)).comp hd).inv_tendsto_atTop

variable [NeZero n] (h : 2 ≤ n)

theorem matrix_survival (r : ℝ) :
    ‖matrixPulse h (resonant r)‖^2 = survival n r := by
  rw [matrix_response h (resonant_cover r), resonant_probability]
  rfl

theorem particle_survival (r : ℝ) :
    ‖particlePulse h (resonant r)‖^2 = survival n r := by
  rw [← pulse_match, matrix_survival]

theorem pulse_nontrivial (hr : r ≠ 0) :
    matrixPulse h (resonant r) ≠ matrixPulse h silent ∧
    particlePulse h (resonant r) ≠ particlePulse h silent := by
  rw [← pulse_match, ← pulse_match, (pulse_zero h).1]
  have p : matrixPulse h (resonant r) ≠ 1 := by
    intro e
    have m := matrix_survival h r
    rw [e, norm_one, one_pow] at m
    exact (survival_lt_one h hr).2.ne m.symm
  exact ⟨p,p⟩

theorem rank_test [NeZero m] (g : 2 ≤ m) (hr : r ≠ 0) :
    ‖matrixPulse h (resonant r)‖^2 = ‖particlePulse g (resonant r)‖^2 ↔ n = m := by
  rw [matrix_survival, particle_survival]
  constructor
  · intro e
    rcases lt_trichotomy n m with p|p|p
    · exact False.elim ((survival_strict h p hr).ne e.symm)
    · exact p
    · exact False.elim ((survival_strict g p hr).ne e)
  · exact fun p => congrArg (fun k => survival k r) p

end
end Theory.MatrixOscillator
