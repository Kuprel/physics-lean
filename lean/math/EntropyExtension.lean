import math.ZhangYeung
import math.RegisterPurification

/-!
# Zhang–Yeung from an auxiliary register

Write `r(t)` for the entropy gained on adjoining a register R to t.
Only submodularity with R present and the fact that conditioning reduces
this gain are used. R is never a conditioning register in the conclusion.
-/

namespace Theory.ZhangYeung
open RegisterEntropy UnsolvedTargets
noncomputable section
open scoped ComplexOrder

/-- The two properties of a conditional entropy needed in the argument. -/
def Admissible (S r : Profile) : Prop := Antitone r ∧ Submodular (S + r)

variable {S r : Profile}

/-- A joint entropy profile on the five labels provides an admissible gain. -/
theorem of_extension (P : Finset (Option (Fin 4)) → ℝ) (hp : Submodular P)
    (old : ∀ t, P (lift t) = S t)
    (more : ∀ t, P (insert none (lift t)) = S t + r t) : Admissible S r := by
  constructor
  · intro a b hab
    have h := hp (insert none (lift a)) (lift b)
    have hu : insert none (lift a) ∪ lift b = insert none (lift b) := by
      ext i
      cases i with
      | none => simp
      | some i => simp [or_iff_right_of_imp (show i ∈ a → i ∈ b from fun hi => hab hi)]
    have hi : insert none (lift a) ∩ lift b = lift a := by
      ext i
      cases i with
      | none => simp
      | some i => simp [and_iff_left_of_imp (show i ∈ a → i ∈ b from fun hi => hab hi)]
    rw [hu,hi,more,more,old,old] at h
    linarith
  · intro a b
    have h := hp (insert none (lift a)) (insert none (lift b))
    have hu : insert none (lift a) ∪ insert none (lift b) = insert none (lift (a ∪ b)) := by
      ext i; cases i <;> simp
    have hi : insert none (lift a) ∩ insert none (lift b) = insert none (lift (a ∩ b)) := by
      ext i; cases i <;> simp
    rw [hu,hi,more,more,more,more] at h
    exact h

/-- Two inequalities with R present control the terms involving D. -/
theorem side_bound (h : Admissible S r) :
    r ∅ + 2 * r Finset.univ - r {0} - r {1} - r {2} ≤
      condInfo S 0 1 3 + info S 2 3 - S ∅ := by
  have u := cond_nonneg h.2 (show (0 : Fin 4) ≠ 1 by decide) 3
  have v := h.2 {2} {3}
  rw [show ({2} ∪ {3} : Finset (Fin 4)) = {2,3} by decide,
    show ({2} ∩ {3} : Finset (Fin 4)) = ∅ by decide] at v
  simp only [condInfo, Pi.add_apply] at u v
  unfold condInfo info
  linarith only [u,v,h.1 (show ({0} : Finset (Fin 4)) ⊆ {0,3} by decide),
    h.1 (show ({1} : Finset (Fin 4)) ⊆ {1,3} by decide),
    h.1 (Finset.subset_univ {0,1,3}), h.1 (Finset.subset_univ {2,3})]

theorem conditioned_bound (h : Admissible S r) {i j : Fin 4} (hij : i ≠ j) (k : Fin 4) :
    r {k} + r Finset.univ - r {i} - r {j} ≤ condInfo S i j k := by
  have u := cond_nonneg h.2 hij k
  simp only [condInfo,Pi.add_apply] at u ⊢
  linarith only [u,h.1 (show ({i} : Finset (Fin 4)) ⊆ {i,k} by simp),
    h.1 (show ({j} : Finset (Fin 4)) ⊆ {j,k} by simp),h.1 (Finset.subset_univ {i,j,k})]

/-- The four discrepancies of an approximate copy of k over i,j.
For an exact copy the first three vanish by matching its marginal.
The fourth vanishes by conditional independence. -/
def copyError (S r : Profile) (i j k : Fin 4) : ℝ :=
  S {k} - r ∅ + 2 * (r {i} - (S {i,k} - S {i})) +
    2 * (r {j} - (S {j,k} - S {j})) +
    3 * (S {i,j,k} - S {i,j} - r Finset.univ)

theorem copy_bounds (h : Admissible S r) (h₀ : S ∅ = 0) :
    -copyError S r 0 1 2 ≤ slack S ∧ -copyError S r 0 2 1 ≤ slack S ∧
      -copyError S r 1 2 0 ≤ slack S := by
  have t := side_bound h
  rw [h₀,sub_zero] at t
  have u := conditioned_bound h (show (0 : Fin 4) ≠ 1 by decide) 2
  have v := conditioned_bound h (show (0 : Fin 4) ≠ 2 by decide) 1
  have w := conditioned_bound h (show (1 : Fin 4) ≠ 2 by decide) 0
  simp only [slack, copyError, condInfo, info] at t u v w ⊢
  simp only [show ({0,2,1} : Finset (Fin 4)) = {0,1,2} by decide,
    show ({1,2,0} : Finset (Fin 4)) = {0,1,2} by decide] at v w ⊢
  simp only [show ({2,0} : Finset (Fin 4)) = {0,2} by decide,
    show ({1,0} : Finset (Fin 4)) = {0,1} by decide,
    show ({2,1} : Finset (Fin 4)) = {1,2} by decide] at v w ⊢
  exact ⟨by linarith only [t,u],by linarith only [t,v],by linarith only [t,w]⟩

theorem of_copy (h : Admissible S r) (h₀ : S ∅ = 0)
    (good : copyError S r 0 1 2 ≤ 0 ∨ copyError S r 0 2 1 ≤ 0 ∨ copyError S r 1 2 0 ≤ 0) :
    zhangYeung S := by
  obtain ⟨a,b,c⟩ := copy_bounds h h₀
  apply criterion.mpr
  rcases good with e|e|e <;> linarith

end
end Theory.ZhangYeung
