import math.D3Frame

/-!
# Coherent states of one spherical giant

The evaluation vector is a binomial. Its quantum charge expectation
is exactly the classical angular momentum at the same point in phase
space. The comparison uses the integrated Hermitian form.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

def kernel (N : ℕ) (w z : ℂ) := (conj w * z + 1)^N

def label (w : ℂ) {N : ℕ} (j : Slot N) := conj (monomial j w)

theorem evaluation (N : ℕ) (w : ℂ) :
    frame (N := N) (label w) = kernel N w := by
  funext z
  rw [frame_sum,kernel,add_pow,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [label,monomial,monomial,map_mul,map_pow,mul_pow,one_pow,mul_one,← factor_sq i]
  ring

theorem coherent (N : ℕ) (w : ℂ) : Quantized N (kernel N w) := by
  rw [← evaluation]
  exact in_frame _

theorem reproduce {N : ℕ} {f : ℂ → ℂ} (h : Quantized N f) (w : ℂ) :
    gram N (kernel N w) f = f w := by
  obtain ⟨a,rfl⟩ := complete h
  rw [← evaluation,frame_gram,frame_sum]
  simp only [label,starRingEnd_self_apply,mul_comm]

def angularMomentum (f : ℂ → ℂ) (z : ℂ) := z * deriv f z

theorem angular_on_frame {N : ℕ} (a : Slot N → ℂ) :
    angularMomentum (frame a) = frame (fun j => j.val * a j) := by
  have d (z : ℂ) (i : Slot N) :
      HasDerivAt (fun t => a i * monomial i t)
        (a i * (factor i * (i.val * z^(i.val-1)))) z := by
    simpa only [monomial,mul_one] using!
      ((((hasDerivAt_id' z).pow i.val).const_mul (factor i)).const_mul (a i))
  funext z
  have e : HasDerivAt (frame a) (∑ i, a i * (factor i * (i.val * z^(i.val-1)))) z := by
    rw [show frame a = _ from funext (frame_sum a)]
    exact HasDerivAt.fun_sum fun i _ => d z i
  rw [angularMomentum,e.deriv,frame_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [monomial]
  by_cases h : i.val = 0
  · simp [h]
  rw [show z^i.val = z^(i.val-1) * z by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

theorem stable {N : ℕ} {f : ℂ → ℂ} (h : Quantized N f) : Quantized N (angularMomentum f) := by
  obtain ⟨a,rfl⟩ := complete h
  rw [angular_on_frame]
  exact in_frame _

def expected (N : ℕ) (w : ℂ) :=
  gram N (kernel N w) (angularMomentum (kernel N w)) /
    gram N (kernel N w) (kernel N w)

theorem moment_map (N : ℕ) (w : ℂ) : expected N w = (height N (‖w‖^2):ℂ) := by
  have e (z : ℂ) : deriv (kernel N w) z =
      N * (conj w * z + 1)^(N-1) * conj w := by
    simpa only [kernel,mul_one] using!
      ((((hasDerivAt_id' z).const_mul (conj w)).add_const 1).pow N).deriv
  rw [expected,reproduce (stable (coherent _ _)),reproduce (coherent _ _),angularMomentum,e,
    kernel,height,fraction]
  have q : conj w * w = (‖w‖:ℂ)^2 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  push_cast
  rw [q,add_comm ((‖w‖:ℂ)^2)]
  have ne : (1:ℂ) + (‖w‖:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1+‖w‖^2 ≠ 0 by positivity)
  cases N with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ _ n]
    field_simp
    linear_combination q

theorem mechanical (N : ℕ) {w : ℂ} (h : w ≠ 0) :
    expected N w = (momentum N (Real.sqrt (fraction (‖w‖^2))) 0 1:ℂ) := by
  rw [moment_map,orbit_charge N (sq_pos_of_pos (norm_pos_iff.mpr h))]

theorem highest (N : ℕ) (w : ℂ) (h : 0 < N) : (expected N w).re < N := by
  rw [moment_map,Complex.ofReal_re,height,fraction]
  exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr
    (by linarith))

end
end Theory.Giant
