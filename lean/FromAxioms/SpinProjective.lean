import FromAxioms.SpinRootLift
import FromAxioms.SpinBruhat

/-!
# Lifting a continuous projective Lorentz action

An action on the proper orthochronous frames pulls back to an even
action on SL(2,ℂ). Its lifts on the elementary subgroups satisfy the
Bruhat relations and determine a unique continuous group homomorphism.
-/
namespace FromAxioms.SpinProjective

open SpinFrame SpinElementary CentralPhases SpinRootLift
open scoped commutatorElement
noncomputable section

variable {U Q : Type*} [Group U] [Group Q] [TopologicalSpace U] [TopologicalSpace Q]
  (D : Extension U Q) (ρ : Spinor →* Q)

theorem rigid (f g : Spinor →* U) (same : ∀ a, D.π (f a) = D.π (g a)) :
    f = g := by
  have he (a b : Spinor) : f ⁅a,b⁆ = g ⁅a,b⁆ := by
    rw [map_commutatorElement, map_commutatorElement, ← D.comm_project,
      ← D.comm_project, same, same]
  have key (X' : ℂ → Spinor) (add : ∀ a b, X' (a+b) = X' a * X' b)
      (rev : ∀ z, turn * X' z * turn⁻¹ = X' (-z)) (z : ℂ) : f (X' z) = g (X' z) := by
    have eq : ⁅turn, X' (-z/2)⁆ = X' z := by
      rw [commutatorElement_def, rev, mul_inv_eq_iff_eq_mul, ← add]
      congr 1
      ring
    rw [← eq, he]
  exact SpinBruhat.ext (key X X_add rev_X) (key Y Y_add rev_Y)

variable [IsTopologicalGroup U] [T2Space U]

theorem relations (c : Continuous ρ) (even : ∀ a, ρ (-a) = ρ a) :
    SpinBruhat.Relations (upper D ρ) (lower D ρ) (weyl D ρ) (diag D ρ) := by
  refine ⟨upper_add D ρ, upper_zero D ρ, fun _ => rfl, diag_w D ρ, diag_one D ρ,
    diag_mul D ρ c, diag_upper D ρ, ?_, ?_⟩
  · intro z
    have he := weyl_upper D ρ even (show (-1 : ℂ) ≠ 0 by simp) z
    rw [weyl_neg, inv_inv, inv_neg, inv_one, neg_sq, one_pow, one_mul] at he
    calc
      _ = weyl D ρ 1 * ((weyl D ρ 1)⁻¹ * upper D ρ z * weyl D ρ 1) := by group
      _ = _ := by rw [he]
  · have h := diag_mul D ρ c (show (-1 : ℂ) ≠ 0 by simp) (show (-1 : ℂ) ≠ 0 by simp)
    rw [neg_mul_neg, one_mul, diag_one] at h
    apply inv_injective
    rw [mul_inv_rev, ← weyl_neg, ← eq_inv_of_mul_eq_one_left h.symm]
    rfl

theorem lift (c : Continuous ρ) (even : ∀ a, ρ (-a) = ρ a) :
    ∃! f : Spinor →* U, Continuous f ∧ ∀ a, D.π (f a) = ρ a := by
  let r := relations D ρ c even
  let f := SpinBruhat.build r
  have he : D.π.comp f = ρ := by
    apply SpinBruhat.ext
    · intro z
      rw [MonoidHom.comp_apply, SpinBruhat.upper r, upper_proj]
    · intro z
      rw [MonoidHom.comp_apply, SpinBruhat.lower r, lower_proj]
  have hp (a) : D.π (f a) = ρ a := DFunLike.congr_fun he a
  exact ⟨f, ⟨SpinBruhat.continuous_build r (continuous_root D ρ c X continuous_X)
    (continuous_root D ρ c Y continuous_Y), hp⟩, fun g hg =>
      rigid D g f fun a => (hg.2 a).trans (hp a).symm⟩

theorem lorentz (P : Helicity.properFrames →* Q) (c : Continuous P) :
    ∃! f : Spinor →* U, Continuous f ∧ ∀ a, D.π (f a) = P (project a) :=
  lift D (P.comp project) (c.comp SpinTopology.continuous_project) fun a =>
    congrArg P (project_neg a)

end
end FromAxioms.SpinProjective
