import math.D3TraceShare

/-!
# Squared norm of a light trace before subtracting the center

A positive power trace on the filled sea gives one hole per allowed
orbital. Orthogonality leaves a sum of rising factorials. For degree
zero the trace is the constant N, so its squared norm is N².
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock Finset
open scoped InnerProductSpace
variable {N q : ℕ}

def rawTrace (N q : ℕ) : Table N := rise N q (ket (zeroIndex positiveCharge))

def bare (N q : ℕ) : ℝ :=
  if q = 0 then (N:ℝ)^2 else ∑ j ∈ Ico (N-q) N, ((j+1).ascFactorial q:ℝ)

theorem raw_expand (N q : ℕ) : expand N (rawTrace N q) = power N q * sea N := by
  rw [rawTrace,rise_formula,expand_ket,state,rest,ground_det]

theorem bare_sum (d : 0 < q) (N : ℕ) : bare N q =
    ∑ j : Fin N with N ≤ j.val+q, ((j.val+1).ascFactorial q:ℝ) := by
  rw [bare,ite_eq_right d.ne']
  symm
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have := (mem_filter.mp hj).2
    exact mem_Ico.mpr ⟨by omega,j.isLt⟩
  · exact fun _ _ _ _ e => Fin.ext e
  · intro j hj
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    exact ⟨⟨j,b⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,rfl⟩
  · exact fun _ _ => rfl

theorem excited_pair (d : 0 < q) (j : Fin N) :
    ⟪embed (excited q j),embed (power N q * sea N)⟫_ℂ =
      if N ≤ j.val+q then ((j.val+1).ascFactorial q:ℂ) * ⟪embed (sea N),embed (sea N)⟫_ℂ
      else 0 := by
  rw [raise_sea,map_sum,inner_sum,sum_eq_single_of_mem j (mem_univ _)]
  · split
    next h =>
      have p := weighted_sign q j
      rw [ratio_rising,inv_mul_eq_div,div_eq_iff
        (by exact_mod_cast (Nat.ascFactorial_pos j.val q).ne')] at p
      rw [excited,det_norm (allowed h),sea_norm,p,Complex.ofReal_mul,Complex.ofReal_natCast]
      ring
    next h =>
      rw [blocked d (lt_of_not_ge h),map_zero,inner_zero_left]
  exact fun i _ ne => excited_orthogonal d ne.symm

theorem bare_norm (N q : ℕ) :
    ⟪signal N (rawTrace N q),signal N (rawTrace N q)⟫_ℂ = (bare N q:ℂ) := by
  apply mul_right_cancel₀ (inner_self_ne_zero.mpr (sea_vector_ne N) :
    ⟪embed (sea N),embed (sea N)⟫_ℂ ≠ 0)
  rw [gram,raw_expand]
  by_cases z : q = 0
  · subst q
    have s : power N 0 * sea N = (N:ℂ) • sea N := by
      simp [power,Nat.cast_smul_eq_nsmul]
    rw [s,map_smul,inner_smul_left,inner_smul_right,map_natCast,bare,ite_eq_left rfl,
      Complex.ofReal_pow,Complex.ofReal_natCast]
    ring
  have d : 0 < q := by omega
  conv_lhs => lhs; rw [raise_sea,map_sum]
  rw [sum_inner,bare_sum d,Complex.ofReal_sum,sum_mul,sum_filter]
  exact sum_congr rfl fun j _ => by rw [excited_pair d,Complex.ofReal_natCast]

end
end Theory.Giant.Sea
