import math.WilsonResampling

/-!
# Bounds on marginal densities from the interactions touching a wall

At fixed hidden links, only the terms touching the visible links can
change. The resulting likelihood ratio bound passes through integration
and controls the marginal relative to product Haar measure.
-/
namespace Theory.WallMarginal
noncomputable section
set_option autoImplicit false
open MeasureTheory Set WilsonResampling
open scoped Classical

variable {I J G : Type}

def touches [Fintype J] (s : J → Set I) (A : Set I) : Finset J :=
  Finset.univ.filter fun j => (s j ∩ A).Nonempty

variable [TopologicalSpace G]

def Ratio (D : C(I → G,ℝ)) (A : Set I) (b : ℝ) :=
  ∀ x y, EqOn x y Aᶜ → D x ≤ b * D y

theorem local_terms [Fintype J] {s : J → Set I} {e : J → C(I → G,ℝ)}
    (u : ∀ j, Uses (s j) (e j)) {w : J → ℝ}
    (h : ∀ j x y, e j y - e j x ≤ w j) (A : Set I) :
    Ratio (density e) A (Real.exp (∑ j ∈ touches s A, w j)) := by
  intro x y a
  change Real.exp _ ≤ _ * Real.exp _
  rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,neg_sub_neg,
    ← Finset.sum_sub_distrib,touches,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  split
  · exact h j x y
  next d =>
    have r : s j ⊆ Aᶜ := fun i b c => d ⟨i,b,c⟩
    exact sub_nonpos.mpr ((u j x y (a.mono r)).symm.le)

variable [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure (I → G)) [IsProbabilityMeasure μ]
    {D : C(I → G,ℝ)} {A : Set I} {b : ℝ}

def marginal (D : C(I → G,ℝ)) (A : Set I) : C(I → G,ℝ) :=
  (∫ x, D x ∂μ)⁻¹ • prior μ Aᶜ D

def weighted (D : C(I → G,ℝ)) (A : Set I) (f : C(I → G,ℝ)) : C(I → G,ℝ) :=
  (∫ x, D x ∂μ)⁻¹ • prior μ Aᶜ (D*f)

variable [μ.IsMulRightInvariant]

theorem prior_ratio (r : Ratio D A b) (x y : I → G) :
    prior μ Aᶜ D x ≤ b * prior μ Aᶜ D y := by
  let w := mask A (x*y⁻¹) * y
  have z : EqOn x w Aᶜᶜ := by
    rw [compl_compl]
    intro i hi
    simp [w,mask,hi,mul_assoc]
  rw [prior_outside μ Aᶜ D x w z,prior_apply,prior_apply,← integral_const_mul]
  have i (t : I → G) : Integrable (fun v => D (mask Aᶜ v * t)) μ :=
    (D.continuous.comp ((mask_continuous Aᶜ).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono (i w) ((i y).const_mul b) fun v => r _ _ ?_
  intro j hj
  exact congrArg ((mask Aᶜ v j) * ·) (mask_agree A (x*y⁻¹) y hj)

theorem weighted_eq (hd : ∀ x, 0 < D x) (A : Set I) (f : C(I → G,ℝ)) :
    weighted μ D A f = marginal μ D A * resample μ D hd Aᶜ f := by
  rw [weighted,← resample_num μ D hd Aᶜ f,prior_product _ _ (resample_outside μ D hd Aᶜ f),
    marginal,smul_mul_assoc]

variable [μ.IsMulLeftInvariant]

theorem bounds (hd : ∀ x, 0 < D x) (r : Ratio D A b) (x : I → G) :
    1 ≤ b * marginal μ D A x ∧ marginal μ D A x ≤ b := by
  have p := partition_pos μ D hd
  have l := integral_mono (int_cont μ (prior μ Aᶜ D))
    (integrable_const (b * prior μ Aᶜ D x)) (fun y => prior_ratio μ r y x)
  have h := integral_mono (integrable_const (prior μ Aᶜ D x))
    ((int_cont μ (prior μ Aᶜ D)).const_mul b) (fun y => prior_ratio μ r x y)
  rw [integral_const,probReal_univ,one_smul,prior_integral] at l
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,prior_integral] at h
  rw [marginal,ContinuousMap.smul_apply,smul_eq_mul,inv_mul_eq_div,← mul_div_assoc,
    le_div_iff₀ p,one_mul,div_le_iff₀ p]
  exact ⟨l,h⟩

end
end Theory.WallMarginal
