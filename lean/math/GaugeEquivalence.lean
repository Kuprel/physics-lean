import math.MaxwellWave

/-!
# Global gauge equivalence on flat spacetime

Two arbitrary smooth one-forms have the same field strength exactly
when their difference is a smooth exact one-form. No field equations,
boundary conditions or gauge condition enter this equivalence.
-/

namespace Theory.Retarded
noncomputable section
open MaxwellPotential Set
open scoped ContDiff

variable {A B : Covector} {χ : Scalar}

theorem gradient_smooth (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (fderiv ℝ χ) :=
  (contDiff_infty_iff_fderiv.mp h).2

theorem gradient_curl (h : ContDiff ℝ ∞ χ) : strength (fderiv ℝ χ) = 0 := by
  funext u v
  change dir u (dir v χ) - dir v (dir u χ) = 0
  rw [commute h u v,sub_self]

theorem gradient_div (χ : Scalar) : divergence (fderiv ℝ χ) = wave χ := rfl

theorem strength_sub (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    strength (B-A) = strength B - strength A := by
  have d u v : dir u (component (B-A) v) =
      dir u (component B v) - dir u (component A v) :=
    dir_sub (smooth_component hb v) (smooth_component ha v) u
  funext u v
  rw [strength,d,d,Pi.sub_apply,Pi.sub_apply,strength,strength]
  abel

theorem gradient_of_flat (h : ContDiff ℝ ∞ A) (hz : strength A = 0) :
    ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ A = fderiv ℝ χ := by
  have sym (x : Event) (_ : x ∈ univ) (u v : Event) :
      fderiv ℝ A x u v = fderiv ℝ A x v u := by
    apply sub_eq_zero.mp
    change curl A x u v = 0
    rw [← strength_eq_curl h,hz]
    rfl
  obtain ⟨χ,hχ⟩ := (convex_univ (𝕜 := ℝ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (h.differentiable (by simp)).differentiableOn sym
  have he : fderiv ℝ χ = A := funext fun x => (hχ x (mem_univ x)).fderiv
  exact ⟨χ,contDiff_infty_iff_fderiv.mpr
    ⟨fun x => (hχ x (mem_univ x)).differentiableAt,by rw [he]; exact h⟩,he.symm⟩

theorem gauge_iff (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    strength B = strength A ↔ ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ B-A = fderiv ℝ χ := by
  rw [← sub_eq_zero,← strength_sub ha hb]
  constructor
  · exact gradient_of_flat (hb.sub ha)
  · rintro ⟨χ,hχ,e⟩
    rw [e,gradient_curl hχ]

end
end Theory.Retarded
