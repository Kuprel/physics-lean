import math.D3Gaps
import math.FermionCenter
import math.SlaterNorm

/-!
# An obstruction at every nonempty diagram

A positive gap permits the particle immediately above it to fall
by one level. Distinct permitted moves give orthogonal determinants.
Consequently no individual excited diagram is independent of the
center of mass.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset CompletedFock
open scoped InnerProductSpace

variable {N : ℕ}

def levels (a : Diagram N) := (fill N a).val
def state (a : Diagram N) := det (levels a)

theorem strict (a : Diagram N) : StrictMono (levels a) := (fill N a).property

theorem rest (N : ℕ) : levels (zeroIndex (positiveCharge (N := N))) = base N := by
  funext i
  rw [levels,entry]
  simp [zeroIndex,base]

theorem hole (a : Diagram N) (i : Fin N) (h : 0 < gaps N a i) :
    0 < levels a i ∧ ∀ j, levels a j ≠ levels a i - 1 := by
  have d : 0 < levels a i := by
    change 0 < cumulative (gaps N a) i
    exact Nat.add_pos_right _ (sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_Iic.mpr le_rfl,h⟩)
  refine ⟨d,fun j => ?_⟩
  by_cases u : j < i
  · have s : ∑ k ∈ Iic j, gaps N a k < ∑ k ∈ Iic i, gaps N a k :=
      sum_lt_sum_of_subset (Iic_subset_Iic.mpr u.le) (mem_Iic.mpr le_rfl)
        (by rw [mem_Iic]; exact not_le.mpr u) h (fun _ _ _ => Nat.zero_le _)
    change j.val + ∑ k ∈ Iic j, gaps N a k ≠ i.val + ∑ k ∈ Iic i, gaps N a k - 1
    have : j.val < i.val := u
    omega
  have w := (strict a).monotone (le_of_not_gt u)
  omega

theorem lowered {s : Levels N} (mono : StrictMono s) (i : Fin N)
    (h : ∀ j, s j ≠ s i - 1) : Function.Injective (lower s i 1) := by
  intro j k e
  by_cases u : j = i
  · subst j
    by_contra d
    rw [lower,Function.update_self,Function.update_of_ne (Ne.symm d)] at e
    exact h k e.symm
  by_cases v : k = i
  · subst k
    rw [lower,Function.update_self,Function.update_of_ne u] at e
    exact (h j e).elim
  rw [lower,Function.update_of_ne u,Function.update_of_ne v] at e
  exact mono.injective e

theorem corner_pair {s : Levels N} (mono : StrictMono s) (i : Fin N)
    (h : ∀ j, s j ≠ s i - 1) :
    ⟪embed (det (lower s i 1)),embed (down N 1 (det s))⟫_ℂ =
      (s i:ℂ) * ((N.factorial:ℂ) * (unsigned (lower s i 1):ℂ)) := by
  rw [down_det,map_sum,inner_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_smul,inner_smul_right,Nat.descFactorial_one,det_norm (lowered mono i h)]
  intro j _ ne
  rw [map_smul,inner_smul_right]
  have u : ⟪embed (det (lower s j 1)),embed (det (lower s i 1))⟫_ℂ = 0 := by
    apply Slater.disjoint (j := i)
    intro k
    rw [lower,lower,Function.update_self]
    by_cases d : k = j
    · subst k
      rw [Function.update_self]
      have l := h i
      have g := h j
      have t := mono.injective.ne ne
      omega
    rw [Function.update_of_ne d]
    exact h k
  rw [inner_eq_zero_symm.mp u,mul_zero]

theorem uncentered (a : Diagram N) (i : Fin N) (h : 0 < gaps N a i) :
    down N 1 (state a) ≠ 0 := by
  intro z
  obtain ⟨u,v⟩ := hole a i h
  have w := corner_pair (strict a) i v
  rw [← state,z,map_zero,inner_zero_right] at w
  have t : 0 < unsigned (lower (levels a) i 1) := prod_pos fun _ _ => by positivity
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr u.ne') (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) (Complex.ofReal_ne_zero.mpr t.ne'))) w.symm

theorem center_test (a : Diagram N) :
    state a ∈ relative N ↔ a = zeroIndex positiveCharge := by
  constructor
  · intro h
    have e := (centered _).mp h.2
    apply (gaps N).injective
    funext i
    exact Nat.eq_zero_of_not_pos fun d => uncentered a i d e
  rintro rfl
  rw [state,rest,ground_det]
  exact sea_mem N

end
end Theory.Giant.Sea
