import Mathlib
import math.Irreducible

/-!
# Inverting a commutator on the off-diagonal blocks

The derivative of X²-X is invertible on the diagonal blocks and
zero on the other two. On those blocks use the commutator with H.
A spectral band contains whole eigenspaces, so no intertwiner can
mix it with its complement.
-/
namespace Theory.Adiabatic
noncomputable section
open Filter Topology
open scoped ContDiff
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def D (P : A) := ContinuousLinearMap.mul ℝ A P + (ContinuousLinearMap.mul ℝ A).flip P -
  ContinuousLinearMap.id ℝ A

def ad (H : A) := ContinuousLinearMap.mul ℝ A H - (ContinuousLinearMap.mul ℝ A).flip H

def off (P : A) := ContinuousLinearMap.id ℝ A - (D P).comp (D P)

def T (H P : A) := D P + (off P).comp (ad H)

theorem D_apply (P X : A) : D P X = P*X + X*P - X := rfl
theorem ad_apply (H X : A) : ad H X = H*X - X*H := rfl
theorem off_apply (P X : A) : off P X = X - D P (D P X) := rfl
theorem T_apply (H P X : A) : T H P X = D P X + off P (ad H X) := rfl

structure Band (H P : A) : Prop where
  idem : P*P = P
  comm : H*P = P*H
  separated : ∀ X, H*X = X*H → P*X = X*P

variable {P H : A}

theorem cube (h : P*P = P) (X : A) : D P (D P (D P X)) = D P X := by
  have l (x : A) : P*(P*x) = P*x := by rw [← mul_assoc,h]
  simp only [D_apply,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,h,l]
  abel

theorem off_diag (h : P*P = P) (X : A) : D P (off P X) = 0 := by
  rw [off_apply,map_sub,cube h,sub_self]

theorem interchange (h : H*P = P*H) (X : A) : D P (ad H X) = ad H (D P X) := by
  have l (x : A) : H*(P*x) = P*(H*x) := by rw [← mul_assoc,h,mul_assoc]
  simp only [D_apply,ad_apply,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,h,l]
  abel

theorem Band.solve (h : Band H P) {Y X : A} (hy : D P Y = 0) (he : T H P X = Y) :
    D P X = 0 ∧ ad H X = Y := by
  have hh := congrArg (D P) he
  rw [T_apply,map_add,off_diag h.idem,add_zero,hy] at hh
  have d : D P X = 0 := (cube h.idem X).symm.trans (by rw [hh,map_zero])
  rw [T_apply,off_apply,d,zero_add,interchange h.comm,d,map_zero,map_zero,sub_zero] at he
  exact ⟨d,he⟩

theorem Band.ker (h : Band H P) (X : A) (hx : T H P X = 0) : X = 0 := by
  obtain ⟨d,c⟩ := h.solve (map_zero _) hx
  rw [ad_apply,sub_eq_zero] at c
  rw [D_apply,← h.separated X c,sub_eq_zero] at d
  have hz := congrArg (fun y => P*y) d
  simp only [mul_add,← mul_assoc,h.idem] at hz
  have he := add_left_cancel (hz.trans (add_zero _).symm)
  rw [he,zero_add] at d
  exact d.symm


theorem Band.invertible [FiniteDimensional ℝ A] [CompleteSpace A] (h : Band H P) :
    (T H P).IsInvertible := by
  have hi : Function.Injective (T H P).toLinearMap := by
    intro X Y e
    exact sub_eq_zero.mp (h.ker (X-Y) (by rw [map_sub]; exact sub_eq_zero.mpr e))
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective (T H P)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs),rfl⟩


end
end Theory.Adiabatic

/-! ## A continuously selected isolated band inherits the smoothness of H -/

namespace Theory.Adiabatic
noncomputable section
open Filter Topology
open scoped ContDiff
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
section Parameters
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H P : E → A}

def constraint (H : E → A) (Q : A) (z : E × A) :=
  z.2 * z.2 - z.2 + off Q (ad (H z.1) z.2)

theorem smooth_equation (h : ContDiff ℝ 2 H) (Q : A) : ContDiff ℝ 2 (constraint H Q) := by
  unfold constraint
  simp only [ad_apply]
  fun_prop

theorem jacobian (h : ContDiff ℝ 2 H) (Q : A) (s : E) :
    (fderiv ℝ (constraint H Q) (s,Q)).comp (ContinuousLinearMap.inr ℝ E A) = T (H s) Q := by
  apply ContinuousLinearMap.ext
  intro X
  let v (t : ℝ) := Q + t • X
  have dv : HasDerivAt v X 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add Q).congr_deriv (by simp)
  have dz := (hasDerivAt_const (0:ℝ) s).prodMk dv
  have hz : v 0 = Q := by simp [v]
  have d := ((smooth_equation h Q).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 dz
  have dh := ((dv.mul dv).sub dv).add
    ((off Q).hasFDerivAt.comp_hasDerivAt 0 ((ad (H s)).hasFDerivAt.comp_hasDerivAt 0 dv))
  have he := d.unique dh
  rw [hz,add_comm (X*Q)] at he
  exact he

variable [FiniteDimensional ℝ A] [CompleteSpace A]

theorem smooth [CompleteSpace E] (h : ContDiff ℝ 2 H) (hp : Continuous P) (hb : ∀ s, Band (H s) (P s)) :
    ContDiff ℝ 2 P := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have hf := (smooth_equation h (P s)).contDiffAt (x := (s,P s))
  have hi := (hb s).invertible
  rw [← jacobian h] at hi
  have ht : Tendsto (fun t => (t,P t)) (𝓝 s) (𝓝 (s,P s)) :=
    (continuous_id.prodMk hp).continuousAt
  have he (t : E) : constraint H (P s) (t,P t) = 0 := by
    rw [constraint,ad_apply,(hb t).idem,(hb t).comm,sub_self,sub_self,map_zero,add_zero]
  apply (hf.contDiffAt_implicitFunction (by decide) hi).congr_of_eventuallyEq
  filter_upwards [ht.eventually (hf.eventually_apply_eq_iff_implicitFunction (by decide) hi)]
    with t hh
  exact (hh.mp ((he t).trans (he s).symm)).symm

end Parameters

variable {H P : ℝ → A} [FiniteDimensional ℝ A] [CompleteSpace A]

def solution (H P : ℝ → A) (s : ℝ) :=
  (T (H s) (P s)).inverse (deriv P s)

omit [FiniteDimensional ℝ A] [CompleteSpace A] in
theorem derivative_off (hp : ContDiff ℝ 2 P) (hb : ∀ s, P s * P s = P s) (s : ℝ) :
    D (P s) (deriv P s) = 0 := by
  have d := (hp.differentiable (by decide) s).hasDerivAt
  have he := (d.mul d).deriv
  have e : P * P = P := funext hb
  rw [e] at he
  rw [D_apply,add_comm,← he,sub_self]

theorem solution_comm (h : ContDiff ℝ 2 H) (hp : Continuous P) (hb : ∀ s, Band (H s) (P s))
    (s : ℝ) : H s * solution H P s - solution H P s * H s = deriv P s := by
  have he := (hb s).invertible
  exact ((hb s).solve (derivative_off (smooth h hp hb) (fun t => (hb t).idem) s)
    (X := solution H P s) (he.inverse_apply_eq.mp rfl).symm).2

theorem solution_smooth (h : ContDiff ℝ 2 H) (hp : Continuous P) (hb : ∀ s, Band (H s) (P s)) :
    ContDiff ℝ 1 (solution H P) := by
  have p := smooth h hp hb
  have ht : ContDiff ℝ 2 (fun s => T (H s) (P s)) := by
    unfold T off D ad
    fun_prop
  have hi : ContDiff ℝ 2 (fun s => (T (H s) (P s)).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact (hb s).invertible.contDiffAt_map_inverse.comp s ht.contDiffAt
  exact (hi.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).clm_apply p.deriv'


end
end Theory.Adiabatic
