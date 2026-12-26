import math.D3TraceMoves
import Mathlib.Tactic.LinearCombination

/-!
# The trace-subtraction factor for emission from a column

Each nonzero downward jump on a column has one alternating sign.
The zero jump counts all N levels. The centered binomial sum can
therefore be evaluated before taking the orthogonal projection.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset Filter Topology

def jumpSign (N j : ℕ) : ℂ :=
  if j = 0 then (N:ℂ) else -(-1:ℂ)^j

def dressing (N q : ℕ) : ℝ :=
  (1+(N:ℝ)⁻¹) * ((1+(N:ℝ)⁻¹)^(q-1) - ((N:ℝ)⁻¹)^(q-1))

theorem jump_sum (N q : ℕ) :
    (∑ j ∈ range (q+1), coef N q j * jumpSign N j) =
      -((-1:ℂ) + -(N:ℂ)⁻¹)^q + ((N:ℂ)+1) * (-(N:ℂ)⁻¹)^q := by
  have e (j : ℕ) : jumpSign N j = -(-1:ℂ)^j + (if j = 0 then (N:ℂ)+1 else 0) := by
    by_cases d : j = 0
    · simp [d,jumpSign]
    simp [d,jumpSign]
  simp_rw [e,mul_add,mul_ite,mul_zero]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (by simp),add_pow,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro j _
    unfold coef
    ring
  simp [coef,mul_comm]

variable {N q : ℕ}

theorem emission_factor (h : 0 < q) (N : ℕ) [NeZero N] :
    (∑ j ∈ range (q+1), coef N q j * jumpSign N j) =
      -(-1:ℂ)^q * (dressing N q:ℂ) := by
  cases q with
  | zero => omega
  | succ q =>
    have v : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have t : ((N:ℂ)+1) * (N:ℂ)⁻¹ = 1+(N:ℂ)⁻¹ := by field_simp
    rw [jump_sum,show (-1:ℂ) + -(N:ℂ)⁻¹ = (-1)*(1+(N:ℂ)⁻¹) by ring,
      show -(N:ℂ)⁻¹ = (-1)*(N:ℂ)⁻¹ by ring,mul_pow,mul_pow,dressing,Nat.succ_sub_one]
    push_cast
    rw [pow_succ (1+(N:ℂ)⁻¹),pow_succ ((N:ℂ)⁻¹)]
    linear_combination (-1:ℂ)^(q+1) * ((N:ℂ)⁻¹)^q * t

theorem no_one (N : ℕ) : dressing N 1 = 0 := by simp [dressing]

theorem positive_dressing (d : 2 ≤ q) (N : ℕ) : 0 < dressing N q := by
  apply mul_pos (by positivity : 0 < 1+(N:ℝ)⁻¹)
  exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))

theorem dressing_limit (d : 2 ≤ q) :
    Tendsto (fun N => dressing N q) atTop (𝓝 1) := by
  have z : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have t := z.const_add 1
  simpa only [dressing,add_zero,one_pow,zero_pow (by omega : q-1 ≠ 0),sub_zero,one_mul] using
    t.mul ((t.pow (q-1)).sub (z.pow (q-1)))

end
end Theory.Giant.Sea
