import math.D3ThreePoint
import math.D3LightBounds
import math.D3Emission

/-!
# The normalized extremal coefficient

The denominator normalizes the three states separately. If the
smaller column is removed by the constraint, the expression is
defined as zero. For a genuine three-state comparison require its
charge to be at least two.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
variable {N k q : ℕ}

def extremal (N k q : ℕ) : ℂ :=
  if h : 0 < N ∧ k ≤ N then
    let : NeZero N := ⟨h.1.ne'⟩
    ⟪insertion N (k-q) q (by omega),boundary N k h.2⟫_ℂ /
      ((‖boundary N (k-q) (by omega)‖ * ‖boundary N k h.2‖ * ‖light N q‖ : ℝ) : ℂ)
  else 0

def strength (N k q : ℕ) : ℝ :=
  dressing N q ^ 2 * (((N-k+1).ascFactorial q:ℝ) / lightWeight N q) *
    (retained N (k-q) / retained N k)

def size (q : ℕ) {N k : ℕ} [NeZero N] (h : k ≤ N) : ℝ :=
  dressing N q * ((N-k+1).ascFactorial q:ℝ) * ‖boundary N (k-q) (by omega)‖ /
    (‖boundary N k h‖ * ‖light N q‖)

theorem factor_phase [NeZero N] (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    extremal N k q = -(-1:ℂ)^q * (size q h:ℂ) := by
  rw [extremal,dite_eq_left (show 0 < N ∧ k ≤ N from ⟨NeZero.pos _,h⟩)]
  dsimp only
  rw [three_point h d u,amplitude,size]
  by_cases z : ‖boundary N (k-q) (by omega)‖ = 0
  · simp [z]
  push_cast
  have b := Complex.ofReal_ne_zero.mpr z
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem size_squared [NeZero N] (h : k ≤ N) (d : q ≤ k) :
    size q h ^ 2 = strength N k q := by
  have s : 0 < ((N-k+1).ascFactorial q:ℝ) :=
    by exact_mod_cast Nat.ascFactorial_pos _ _
  have t : 0 < (N.descFactorial (k-q):ℝ) :=
    by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k-q ≤ N)
  rw [size,div_pow,mul_pow,mul_pow,mul_pow,boundary_norm,boundary_norm,light_norm,
    ← split_weight h d,Nat.cast_mul,strength]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem normalized_three_point (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    extremal N k q = -(-1:ℂ)^q * (Real.sqrt (strength N k q):ℂ) := by
  let : NeZero N := ⟨by omega⟩
  have v : 0 ≤ size q h := by
    have := positive_dressing u N
    unfold size
    positivity
  rw [factor_phase h d (by omega),← size_squared h d,Real.sqrt_sq v]

end
end Theory.Giant.Sea
