import math.CycleConvolution

/-!
# Reconstructing a single trace from products

The two families cancel in positive total degree. Marking one
entry of the first family instead gives a matrix power. Counting
all possible marks gives the expansion of the trace.
-/
namespace Theory.MatrixOscillator.Cycle
noncomputable section
set_option autoImplicit false
open Minor MvPolynomial Finset

variable {N n : ℕ}

def sym (N : ℕ) := tower N 1
def alt (N : ℕ) := tower N (-1)

theorem mark_zero (s t : ℂ) (i j : Fin N) :
    mark (tower N s) (tower N t) 0 i j = 0 := by
  simp [mark,conv,tower_zero]

theorem balanced (N n : ℕ) (i j : Fin N) :
    mark (sym N) (alt N) n i j = - mark (alt N) (sym N) n i j := by
  unfold sym alt
  induction n generalizing i j with
  | zero => rw [mark_zero,mark_zero,neg_zero]
  | succ n ih =>
    rw [mark_next (s := 1) (by norm_num),mark_next (s := -1) (by norm_num),
      conv_swap (tower N (-1))]
    simp only [ih,mul_neg,sum_neg_distrib,map_neg,map_one,neg_mul,one_mul]
    split <;> abel

theorem inverse (d : 0 < n) (N : ℕ) :
    conv (sym N) (alt N) n = 0 := by
  have e : count (conv (sym N) (alt N) n) = 0 := by
    simp only [count,partial_conv,balanced,neg_add_cancel,mul_zero,sum_const_zero]
  have t : count (conv (sym N) (alt N) n) = C (n:ℂ) * conv (sym N) (alt N) n := by
    unfold conv
    rw [count_sum,mul_sum]
    apply sum_congr rfl
    intro a b
    have u := mem_range_succ_iff.mp b
    rw [count_mul,sym,alt,tower_degree (s := 1) (by norm_num),
      tower_degree (s := -1) (by norm_num),Nat.cast_sub u,map_sub]
    ring
  have z : (C (n:ℂ) : Ring N) ≠ 0 := by simp [d.ne']
  exact (mul_eq_zero.mp (t.symm.trans e)).resolve_left z

theorem open_chain (N n : ℕ) (i j : Fin N) :
    mark (sym N) (alt N) (n+1) i j = (matrix N ^ n) j i := by
  induction n generalizing i j with
  | zero =>
    simp [sym,alt,mark_next (s := 1) (by norm_num),mark_zero,
      Matrix.one_apply,conv,tower_zero,eq_comm]
  | succ n ih =>
    rw [sym,mark_next (s := 1) (by norm_num),← sym,inverse (by omega),pow_succ',
      Matrix.mul_apply]
    simp only [ih,mul_zero,ite_self,zero_add]
    rfl

theorem expansion (N n : ℕ) :
    power N (n+1) = ∑ a ∈ range (n+1+1),
      C (a:ℂ) * (sym N a * alt N (n+1-a)) := by
  have t (i : Fin N) : (matrix N ^ (n+1)) i i =
      ∑ j, X (i,j) * mark (sym N) (alt N) (n+1) i j := by
    simp_rw [open_chain]
    rw [pow_succ',Matrix.mul_apply]
    rfl
  rw [power,Matrix.trace]
  simp only [Matrix.diag_apply,t,mark,conv,mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc,show C (a:ℂ) * sym N a = count (sym N a) from
    (tower_degree (s := 1) (by norm_num) N a).symm]
  simp only [count,sum_mul,mul_assoc]

end
end Theory.MatrixOscillator.Cycle
