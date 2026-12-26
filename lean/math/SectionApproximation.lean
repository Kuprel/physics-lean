import Mathlib
import math.Irreducible

/-!
# Approximating a continuous kernel from a finite cover of its sections

Choose a finite net of the sections in the second variable. Continuous
convex weights on the first variable interpolate between nearby sections.
Their squared norms sum to at most one. The second family may use any
centres, so its pointwise square budget can be estimated separately.
-/

set_option autoImplicit false

namespace Theory.SectionApproximation
noncomputable section
open Set Metric
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type} [Fintype ι]

section
variable {Z : Type*} [PseudoMetricSpace Z]

/-- Continuous probabilities, carried by the open balls that contain the point. -/
theorem weights (F : C(X,Z)) (b : ι → Z) {ε : ℝ}
    (cover : ∀ x, ∃ i, dist (F x) (b i) < ε) :
    ∃ w : ι → C(X,ℝ), (∀ i x, 0 ≤ w i x) ∧ (∀ x, ∑ i, w i x = 1) ∧
      ∀ i x, w i x ≠ 0 → dist (F x) (b i) < ε := by
  let r (i : ι) (x : X) := max 0 (ε - dist (F x) (b i))
  let R (x : X) := ∑ i, r i x
  have c (i : ι) : Continuous (r i) := by unfold r; fun_prop
  have k : Continuous R := continuous_finsetSum _ (fun i _ => c i)
  have p (x : X) : 0 < R x := by
    obtain ⟨i,hi⟩ := cover x
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
      ⟨i,Finset.mem_univ _,lt_max_of_lt_right (sub_pos.mpr hi)⟩
  refine ⟨fun i => ⟨fun x => r i x / R x,(c i).div k (fun x => (p x).ne')⟩,?_,?_,?_⟩
  · exact fun i x => div_nonneg (le_max_left _ _) (p x).le
  · intro x
    simp only [ContinuousMap.coe_mk,← Finset.sum_div]
    exact div_self (p x).ne'
  · intro i x h
    by_contra! e
    exact h (by simp [r,max_eq_left (sub_nonpos.mpr e)])

end

variable [CompactSpace Y]

/-- A finite net in the uniform metric suffices for a uniform product
approximation. The centres need not themselves be sections. -/
theorem interpolate (F : C(X × Y,ℂ)) (b : ι → C(Y,ℂ)) {ε : ℝ}
    (cover : ∀ x, ∃ i, dist (F.curry x) (b i) < ε) :
    ∃ a : ι → C(X,ℂ), (∀ x, ∑ i, ‖a i x‖^2 ≤ 1) ∧
      ∀ x y, ‖F (x,y) - ∑ i, star (a i x) * b i y‖ ≤ ε := by
  obtain ⟨w,p,q,v⟩ := weights F.curry b cover
  let a (i : ι) : C(X,ℂ) := ⟨fun x => (w i x : ℂ),Complex.continuous_ofReal.comp (w i).continuous⟩
  refine ⟨a,?_,?_⟩
  · intro x
    apply le_trans _ (q x).le
    refine Finset.sum_le_sum fun i hi => ?_
    have u : w i x ≤ 1 := (Finset.single_le_sum (f := fun j => w j x)
      (fun j _ => p j x) hi).trans_eq (q x)
    simp only [a,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p i x)]
    exact pow_le_of_le_one (p i x) u (by decide)
  intro x y
  have e : F (x,y) - ∑ i, star (a i x) * b i y =
      ∑ i, (w i x : ℂ) * (F (x,y)-b i y) := by
    simp only [a,ContinuousMap.coe_mk,Complex.star_def,Complex.conj_ofReal,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul,← Complex.ofReal_sum,q,Complex.ofReal_one,one_mul]
  rw [e]
  apply (norm_sum_le _ _).trans
  have k : ∑ i, w i x * ε = ε := by rw [← Finset.sum_mul,q,one_mul]
  apply le_trans _ k.le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p i x)]
  by_cases h : w i x = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (p i x)
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := F.curry x) (g := b i) y).trans (v i x h).le

/-- The sections themselves give a finite net for each positive tolerance. -/
theorem finite_sections [CompactSpace X] (F : C(X × Y,ℂ)) {ε : ℝ} (h : 0 < ε) :
    ∃ (m : ℕ) (b : Fin m → C(Y,ℂ)), (∀ i, b i ∈ range F.curry) ∧
      ∀ x, ∃ i, dist (F.curry x) (b i) < ε := by
  obtain ⟨s,t,u,c⟩ := (isCompact_range F.curry.continuous).finite_cover_balls h
  let := u.fintype
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s,fun i => (e.symm i).val,fun i => t (e.symm i).property,?_⟩
  intro x
  obtain ⟨y,hy,hb⟩ := mem_iUnion₂.mp (c (mem_range_self x))
  refine ⟨e ⟨y,hy⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact hb


/-- The number of centres controls the second budget when only a
uniform bound on the kernel is available. -/
theorem section_budget [CompactSpace X] (F : C(X × Y,ℂ)) {b : ι → C(Y,ℂ)}
    (h : ∀ i, b i ∈ range F.curry) (y : Y) :
    ∑ i, ‖b i y‖^2 ≤ Fintype.card ι * ‖F‖^2 := by
  calc
    _ ≤ ∑ _i : ι, ‖F‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨x,e⟩ := h i
      rw [← e,ContinuousMap.curry_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_coe_le_norm _) _
    _ = _ := by simp

end
end Theory.SectionApproximation
