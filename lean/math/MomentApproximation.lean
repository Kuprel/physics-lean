import math.MomentCombinations
import math.MomentSlopes

/-!
# Every finite positive log-convex table is within a factor strictly below two of moments

The number of atoms needed is at most the size of the table.
The orders can be arbitrary distinct real numbers.
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem combine [Nonempty ι] {K : ι → ι → ℝ} (h : Peaks K) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
    ∀ j, 1 < ∑ i, w i*K i j ∧ ∑ i, w i*K i j < 2 := by
  have n : ¬Disjoint (box ι) (combinations K) := by
    intro d
    obtain ⟨y,m,q,u⟩ := separate_box K d
    obtain ⟨z,p,w⟩ := dual_box h y m q
    exact w.not_ge (u z p)
  obtain ⟨v,A,w,p,e⟩ := Set.not_disjoint_iff.mp n
  exact ⟨w,p,fun j => by rw [← e]; exact A j (Set.mem_univ _)⟩

theorem exponential_factor (a b u w : ℝ) (p : 0 < b) :
    w*exp (a + u - log b)*b = w*exp a*exp u := by
  rw [exp_sub,exp_add,exp_log p]
  field_simp

theorem two [Nonempty ι] {s M : ι → ℝ} (p : StrictMono s)
    (u : ∀ i, 0 < M i) (h : OrderedSlopes s (fun i => log (M i))) :
    ∃ a x : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
      ∀ j, M j < ∑ i, a i * (x i)^(s j) ∧ ∑ i, a i * (x i)^(s j) < 2*M j := by
  obtain ⟨v,e⟩ := build_profile p h
  obtain ⟨w,q,o⟩ := combine e
  let a := fun i => w i * exp (log (M i)-v i*s i)
  let x := fun i => exp (v i)
  refine ⟨a,x,fun i => mul_nonneg (q i) (exp_pos _).le,fun _ => exp_pos _,fun j => ?_⟩
  have f : (∑ i, w i * profile s (fun k => log (M k)) v i j) * M j =
      ∑ i, a i * (x i)^(s j) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold profile a x
    rw [← Real.exp_mul,show log (M i)+v i*(s j-s i) = log (M i)-v i*s i+v i*s j by ring,
      exponential_factor _ _ _ _ (u j)]
  rw [← f]
  exact ⟨lt_mul_of_one_lt_left (u j) (o j).1,mul_lt_mul_of_pos_right (o j).2 (u j)⟩

end
end Theory.MomentApproximation
