import Mathlib
import math.Irreducible

/-!
# Extending a quadratic change of variables to a global diffeomorphism

A quadratic perturbation of the identity need not be one-to-one.
First use a smooth cutoff, then shrink the support by conjugating
a small Lipschitz perturbation with a dilation. The resulting map
equals the desired quadratic polynomial in a neighborhood of zero.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Filter
open scoped NNReal ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem small_derivative_injective (A : E →L[ℝ] E) (h : ‖A‖ < 1) :
    Function.Injective (ContinuousLinearMap.id ℝ E + A) := by
  intro x y e
  change x + A x = y + A y at e
  by_contra ne
  have strict := (A.le_opNorm (x-y)).trans_lt
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  have eq : A (x-y) = -(x-y) := by
    rw [map_sub,eq_neg_iff_add_eq_zero]
    calc
      _ = x + A x - (y + A y) := by abel
      _ = 0 := sub_eq_zero.mpr e
  rw [eq,norm_neg,one_mul] at strict
  exact (lt_irrefl _ strict)

theorem small_inverse (f : E → E) (hf : ContDiff ℝ ∞ f)
    {c : ℝ≥0} (hl : LipschitzWith c f) (hc : c < 1) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ Function.LeftInverse g (fun x => x + f x) ∧
      Function.RightInverse g (fun x => x + f x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L := ContinuousLinearEquiv.refl ℝ E
  let F : E → E := fun x => x + f x
  have a : ApproximatesLinearOn F (L : E →L[ℝ] E) Set.univ c := by
    intro x _ y _
    change ‖x + f x - (y + f y) - (x-y)‖ ≤ _
    rw [show x + f x - (y + f y) - (x-y) = f x - f y by abel]
    exact lipschitzWith_iff_norm_sub_le.mp hl x y
  have d : Subsingleton E ∨ c < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h|h
    · exact .inl h
    · right
      change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      simpa using hc
  let e := a.toHomeomorph F d
  have H (x : E) : ∃ B : E ≃L[ℝ] E, HasFDerivAt e (B : E →L[ℝ] E) x := by
    let A := fderiv ℝ f x
    let D := ContinuousLinearMap.id ℝ E + A
    have z : ‖A‖ < 1 := (norm_fderiv_le_of_lipschitz ℝ hl).trans_lt (by exact_mod_cast hc)
    have hi : Function.Injective D.toLinearMap := small_derivative_injective A z
    refine ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi)),?_⟩
    exact (hasFDerivAt_id x).add ((hf.differentiable (by simp)) x).hasFDerivAt
  choose B hB using H
  exact ⟨e.symm,e.contDiff_symm (f₀' := B) hB (contDiff_id.add hf),e.symm_apply_apply,
    e.apply_symm_apply⟩

/-- Scale a compactly supported smooth map to Lipschitz constant
less than one. The positive scale is retained for the change of variables. -/
theorem compact_inverse (h : E → E) (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∃ t : ℝ, 0 < t ∧ ∃ g : E → E, ContDiff ℝ ∞ g ∧
      Function.LeftInverse g (fun x => x + t • h x) ∧
      Function.RightInverse g (fun x => x + t • h x) := by
  obtain ⟨c,hc⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  let t : ℝ := ((c : ℝ)+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,small_inverse _ (contDiff_const.smul hs) (c := ⟨t * c,by positivity⟩) ?_ ?_⟩
  · apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg ht.le]
    change t * _ ≤ t * (c : ℝ) * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hc x y) ht.le
  · change t * (c : ℝ) < 1
    unfold t
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith

theorem quadratic_extension (q : E → E) (hs : ContDiff ℝ ∞ q)
    (hq : ∀ (a : ℝ) (x : E), q (a • x) = (a*a) • q x) :
    ∃ f g : E → E, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      f =ᶠ[𝓝 0] (fun x => x + q x) := by
  let b : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  let h := fun x => b x • q x
  have hd : ContDiff ℝ ∞ h := b.contDiff.smul hs
  obtain ⟨t,ht,g,hg,hl,hr⟩ := compact_inverse h hd b.hasCompactSupport.smul_right
  let f := fun x => x + t • h x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.smul hd)
  refine ⟨fun x => t • f (t⁻¹ • x),fun x => t • g (t⁻¹ • x),
    contDiff_const.smul (hf.comp (contDiff_const.smul contDiff_id)),
    contDiff_const.smul (hg.comp (contDiff_const.smul contDiff_id)),?_,?_,?_⟩
  · intro x
    change t • g (t⁻¹ • t • f (t⁻¹ • x)) = x
    rw [inv_smul_smul₀ ht.ne',show g (f (t⁻¹ • x)) = _ from hl _,smul_inv_smul₀ ht.ne']
  · intro x
    change t • f (t⁻¹ • t • g (t⁻¹ • x)) = x
    rw [inv_smul_smul₀ ht.ne',show f (g (t⁻¹ • x)) = _ from hr _,smul_inv_smul₀ ht.ne']
  · have htend : Tendsto (fun x : E => t⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_const.smul continuous_id : Continuous (fun x : E => t⁻¹ • x)).tendsto 0
    filter_upwards [htend.eventually b.eventuallyEq_one] with x hx
    change b (t⁻¹ • x) = 1 at hx
    change t • (t⁻¹ • x + t • b (t⁻¹ • x) • q (t⁻¹ • x)) = x + q x
    rw [hx,one_smul,hq,smul_add,smul_inv_smul₀ ht.ne',smul_smul,smul_smul]
    congr 1
    rw [show t * t * (t⁻¹ * t⁻¹) = 1 by field_simp,one_smul]

end
end Theory.EinsteinGeometry
