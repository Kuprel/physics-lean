import math.D3LowerColumn
import math.D3TraceAction
import math.D3Survival

/-!
# An exact transition between projected spherical giants

Centered trace annihilation preserves the constraint. Its adjoint
does too, so we can calculate first on an individual diagram and
then project. Only one final projected column is needed.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Finset Submodule
open scoped InnerProductSpace

variable {N k q j : ℕ}

theorem mixed_fall (h : k ≤ N) (d : q ≤ k) (u : j ≤ q) :
    (fall N j * fall N 1 ^ (q-j)) (columnTable N k h) =
      (jumpSign N j * ((N-k+1:ℕ).ascFactorial q:ℂ)) • columnTable N (k-q) (by omega) := by
  have r : k-(q-j)-j = k-q := by omega
  have p : (N-k+1).ascFactorial (q-j) * (N-(k-(q-j))+1).ascFactorial j =
      (N-k+1).ascFactorial q := by
    rw [show N-(k-(q-j))+1 = N-k+1+(q-j) by omega,Nat.ascFactorial_mul_ascFactorial,
      Nat.sub_add_cancel u]
  rw [Module.End.mul_apply,iterated_fall h (by omega : q-j ≤ k),map_smul,
    jump_column _ (by omega : j ≤ k-(q-j)),smul_smul]
  simp only [r,← p,Nat.cast_mul]
  rw [mul_left_comm]

theorem reverse_jump (x y : Table N) (q : ℕ) :
    ⟪signal N (create N q x),signal N y⟫_ℂ = ⟪signal N x,signal N (annihilate N q y)⟫_ℂ := by
  apply mul_right_cancel₀ (show ⟪embed (sea N),embed (sea N)⟫_ℂ ≠ 0 from
    mt inner_self_eq_zero.mp (sea_vector_ne N))
  rw [gram,gram,reverse_pair]

variable [NeZero N]

def amplitude (N k q : ℕ) : ℂ :=
  -(-1:ℂ)^q * (dressing N q:ℂ) * ((N-k+1:ℕ).ascFactorial q:ℂ)

theorem emit (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    annihilate N q (columnTable N k h) =
      amplitude N k q • columnTable N (k-q) (by omega) := by
  rw [annihilate,LinearMap.sum_apply,amplitude,← emission_factor u N,
    sum_mul,Finset.sum_smul]
  apply sum_congr rfl
  intro j hj
  rw [LinearMap.smul_apply,mixed_fall h d (Nat.le_of_lt_succ (mem_range.mp hj)),
    smul_smul,mul_assoc]

theorem project_jump (q : ℕ) {x : Table N} {m : ℕ}
    (h : (fall N 1 ^ (m+1)) x = 0) :
    (sector N).starProjection (signal N (annihilate N q x)) =
      signal N (annihilate N q (eliminate N m x)) := by
  let a := annihilate N q (eliminate N m x)
  obtain ⟨r,t,s⟩ := terminates (annihilate N q x)
  let b := eliminate N r (annihilate N q x)
  have l : b - a ∈ constrained N :=
    (constrained N).sub_mem (eliminates t) (annihilate_preserves q (eliminates h))
  have l' := (exact_on_finite _).mpr l
  have c := (exact_on_finite _).mpr (create_preserves q l)
  have w := (mem_orthogonal _ _).mp (projection_orthogonal x m) _ c
  have v := (mem_orthogonal _ _).mp (projection_orthogonal (annihilate N q x) r) _ l'
  rw [inner_sub_right,reverse_jump,reverse_jump,sub_eq_zero] at w
  rw [inner_sub_right,sub_eq_zero,← w] at v
  rw [s]
  change signal N b = signal N a
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,← map_sub]
  exact sub_eq_zero.mpr v

def physical (N k : ℕ) [NeZero N] (h : k ≤ N) : constrained N :=
  ⟨eliminate N k (columnTable N k h),eliminates (after_column h)⟩

theorem physical_signal (h : k ≤ N) :
    signal N (physical N k h).val = (sector N).starProjection (signal N (columnTable N k h)) :=
  (projection (after_column h)).symm

theorem transition (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    annihilate N q (physical N k h).val =
      amplitude N k q • (physical N (k-q) (by omega)).val := by
  apply signal_injective
  rw [map_smul,physical_signal,← map_smul,← map_smul,← emit h d u,
    project_jump q (after_column h)]
  rfl

end
end Theory.Giant.Sea
