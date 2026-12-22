import physics.ExpandingRows
import physics.ExpandingFringes

/-!
# Three pairs of noisy readings determine three constants

The inverse estimate is global on the parameter box. Each history
has its own unobserved conformal times. The constant here is a
conservative certificate and no optimal conditioning is asserted.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe OrderedVolume Set

def stability : ℝ := 3 * (6*2^2/margin) * alignment

theorem stability_pos : 0 < stability :=
  mul_pos (mul_pos (by norm_num) (div_pos (by norm_num) margin_pos)) alignment_pos

variable {P Q : Parameters} (A : History P) (B : History Q)
  {x y : Fin 3 → ℝ} {ε : ℝ}

theorem observations (hx : times x) :
    margin ≤ det (secondRow A B (x 0)) (secondRow A B (x 1)) (secondRow A B (x 2)) := by
  have a := hx 0
  have b := hx 1
  have c := hx 2
  norm_num at a b c
  apply volume A B <;> linarith

theorem coordinates (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε)
    (i : Fin 3) : |params P Q i| ≤ (6*2^2/margin)*(alignment*ε) := by
  have t (j : Fin 3) := (phase_limits A (limits hx j)).1
  have q (j : Fin 3) : |dot (secondRow A B (x j)) (params P Q)| ≤ alignment*ε := by
    rw [← time_gap A B (t j)]
    exact proper_error A B hx hy h j
  exact recover (second_bound A B (t 0)) (second_bound A B (t 1)) (second_bound A B (t 2))
    margin_pos (observations A B hx) (q 0) (q 1) (q 2) i

theorem inverse (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y ε) :
    |P.κ-Q.κ| + |P.Λ-Q.Λ| + |P.k-Q.k| ≤ stability*ε := by
  have a := coordinates A B hx hy h 0
  have b := coordinates A B hx hy h 1
  have c := coordinates A B hx hy h 2
  change |P.Λ-Q.Λ| ≤ (6*2^2/margin)*(alignment*ε) at c
  norm_num [params,abs_mul] at a b
  norm_num [stability] at c ⊢
  linarith [abs_nonneg (P.k-Q.k)]

theorem exact_parameters (hx : times x) (hy : times y) (h : UnsolvedTargets.ExpandingProbe.close A B x y 0) :
    P.κ = Q.κ ∧ P.Λ = Q.Λ ∧ P.k = Q.k := by
  have e := inverse A B hx hy h
  rw [mul_zero] at e
  have a := abs_nonneg (P.κ-Q.κ)
  have b := abs_nonneg (P.Λ-Q.Λ)
  have c := abs_nonneg (P.k-Q.k)
  refine ⟨?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply abs_eq_zero.mp <;> linarith

theorem solution : UnsolvedTargets.threeConstantRecovery :=
  ⟨fun p => ⟨model p⟩,stability,stability_pos,fun _ _ a b _ _ hx hy _ _ h =>
    inverse a b hx hy h⟩

end
end Theory.ExpandingHistory
