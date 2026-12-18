import math.WilsonLayerLoss

/-!
# Adding the exact action costs of separated link changes

Each term of the action touches at most one selected coordinate.
No independence of the random configuration is required.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Set Finset
open scoped Classical

variable {I J G P : Type} [Group G]


variable (e : J ↪ I) (v : J → G)

def parallel : I → G := Function.extend e v 1

@[simp] theorem parallel_at (j : J) : parallel e v (e j) = v j :=
  e.injective.extend_apply _ _ _

theorem parallel_off {i : I} (h : i ∉ Set.range e) : parallel e v i = 1 :=
  Function.extend_apply' _ _ _ h

variable [TopologicalSpace G]

theorem Uses.parallel_eq {S : Set I} {f : C(I → G,ℝ)} (u : Uses S f)
    (d : ∀ j, e j ∉ S) (x : I → G) : f (parallel e v*x) = f x := by
  apply u
  intro i h
  have o : i ∉ Set.range e := by
    rintro ⟨j,rfl⟩
    exact d j h
  rw [Pi.mul_apply,parallel_off e v o,one_mul]

variable [Fintype J]

theorem Uses.parallel_cost {S : Set I} {f : C(I → G,ℝ)} (u : Uses S f)
    (d : ∀ j k, e j ∈ S → e k ∈ S → j = k) (x : I → G) :
    f (parallel e v*x) - f x = ∑ j, (f (mask {e j} (fun _ => v j) * x) - f x) := by
  have o (j : J) (b : e j ∉ S) : f (mask {e j} (fun _ => v j)*x) - f x = 0 := by
    apply sub_eq_zero.mpr
    apply u
    intro i h
    have n : i ≠ e j := fun r => b (r ▸ h)
    simp [mask,n]
  by_cases h : ∃ j, e j ∈ S
  · obtain ⟨j,t⟩ := h
    rw [Finset.sum_eq_single j]
    · apply congrArg (fun a => a - f x)
      apply u
      intro i b
      by_cases r : i = e j
      · subst i
        simp [mask]
      have c : i ∉ Set.range e := by
        rintro ⟨k,rfl⟩
        exact r (congrArg e (d k j b t))
      simp [mask,r,parallel_off e v c]
    · exact fun k _ a => o k (fun b => a (d k j b t))
    · simp
  · push Not at h
    rw [u.parallel_eq e v h x,sub_self,Finset.sum_eq_zero (fun j _ => o j (h j))]

theorem parallel_action [Fintype P] {S : P → Set I} (f : P → C(I → G,ℝ))
    (u : ∀ p, Uses (S p) (f p))
    (d : ∀ p j k, e j ∈ S p → e k ∈ S p → j = k) (x : I → G) :
    (∑ p, f p (parallel e v*x)) - (∑ p, f p x) =
      ∑ j, ((∑ p, f p (mask {e j} (fun _ => v j)*x)) - (∑ p, f p x)) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [fun p => (u p).parallel_cost e v (d p) x,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]


end
end Theory.WilsonResampling
