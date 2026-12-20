import math.D3ClosedTest
import math.D3Commutator

/-!
# A terminating subtraction of the center oscillator

The alternating sum of rises after falls is the orthogonal projection
in the integrated norm. Every finite wave admits a finite stopping
point, and all valid stopping points give the same answer.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset Submodule
open scoped InnerProductSpace
variable {N : ℕ}

def coefficient (N r : ℕ) : ℂ := (-1:ℂ)^r / ((r.factorial:ℂ) * (N:ℂ)^r)

def eliminate (N m : ℕ) : Module.End ℂ (Table N) :=
  ∑ r ∈ range (m+1), coefficient N r • (rise N 1 ^ r * fall N 1 ^ r)

theorem start (N : ℕ) : eliminate N 0 = 1 := by simp [eliminate,coefficient]

theorem add_term (x : Table N) (m : ℕ) :
    eliminate N (m+1) x = eliminate N m x + coefficient N (m+1) •
      ((rise N 1 ^ (m+1)) ((fall N 1 ^ (m+1)) x)) := by
  rw [eliminate,eliminate,sum_range_succ,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply]

theorem projection_orthogonal (x : Table N) (m : ℕ) :
    signal N (eliminate N m x) - signal N x ∈ (sector N)ᗮ := by
  rw [mem_orthogonal']
  intro y hy
  induction m with
  | zero => simp [start]
  | succ m ih =>
    rw [add_term,map_add,add_sub_right_comm,inner_add_left,ih,zero_add,map_smul,inner_smul_left,
      pow_succ',Module.End.mul_apply,continuous_test hy,mul_zero]

variable [NeZero N]

theorem recurrence (N : ℕ) [NeZero N] (m : ℕ) :
    coefficient N (m+1) * (((m+1:ℕ):ℂ) * N) = -coefficient N m := by
  have u : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have v : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have w : ((m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [coefficient,coefficient,Nat.factorial_succ,Nat.cast_mul,pow_succ,pow_succ]
  field_simp

theorem boundary_term (m : ℕ) (x : Table N) :
    fall N 1 (eliminate N m x) = coefficient N m •
      ((rise N 1 ^ m) ((fall N 1 ^ (m+1)) x)) := by
  induction m with
  | zero => simp [start,coefficient]
  | succ m ih =>
    rw [add_term,map_add,ih,map_smul,through,smul_add,smul_smul,recurrence,neg_smul,
      ← Module.End.mul_apply (fall N 1) (fall N 1 ^ (m+1)),← pow_succ',add_comm _ (-_),
      ← add_assoc,add_neg_cancel,zero_add]

theorem eliminates {m : ℕ} {x : Table N} (h : (fall N 1 ^ (m+1)) x = 0) :
    eliminate N m x ∈ constrained N := by
  change fall N 1 _ = 0
  rw [boundary_term,h,map_zero,smul_zero]

theorem projection {m : ℕ} {x : Table N} (h : (fall N 1 ^ (m+1)) x = 0) :
    (sector N).starProjection (signal N x) = signal N (eliminate N m x) := by
  have d := starProjection_apply_eq_zero_iff (sector N) |>.mpr (projection_orthogonal x m)
  rw [map_sub,starProjection_eq_self_iff.mpr ((exact_on_finite _).mpr (eliminates h)),
    sub_eq_zero] at d
  exact d.symm

theorem stationary {m k : ℕ} {x : Table N} (h : (fall N 1 ^ (m+1)) x = 0)
    (g : (fall N 1 ^ (k+1)) x = 0) : eliminate N m x = eliminate N k x :=
  signal_injective ((projection h).symm.trans (projection g))

theorem terminates (x : Table N) :
    ∃ m, (fall N 1 ^ (m+1)) x = 0 ∧
      (sector N).starProjection (signal N x) = signal N (eliminate N m x) := by
  obtain ⟨m,h⟩ := locally_nilpotent x
  exact ⟨m,h,projection h⟩

end
end Theory.Giant.Sea
