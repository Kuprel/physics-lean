import math.WilsonInfluence

/-!
# Reverse variance bounds for mixtures of independent bond laws

Each individual product law may have a different mean on every link.
Using a common Haar average gives linear tests of the density and
therefore allows arbitrary mixing. Only a one-link cost enters.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)

variable {S : Set I} {K : ℝ}

def fluctuation (f g : C(I → G,ℝ)) := (f-g)*(f-g)

def haarLoss (S : Set I) (f : C(I → G,ℝ)) :=
  fluctuation f (prior μ S f)

theorem cost_le_haar (S : Set I) (f : C(I → G,ℝ)) :
    costOfUpdate μ D p S f ≤ mean μ D (haarLoss μ S f) := by
  apply le_trans (update_min μ D p S f (prior_outside μ S f))
  let v := f - prior μ S f
  change mean μ D (v*v) - mean μ D v * mean μ D v ≤ mean μ D (v*v)
  exact sub_le_self _ (mul_self_nonneg _)

theorem cost_eq_mean (S : Set I) (f : C(I → G,ℝ)) :
    costOfUpdate μ D p S f = mean μ D (fluctuation f (resample μ D p S f)) := by
  let v := f - resample μ D p S f
  have b : mean μ D v = 0 := by simp only [v,map_sub,mean_resample,sub_self]
  change mean μ D (v*v) - mean μ D v * mean μ D v = mean μ D (v*v)
  rw [b,zero_mul,sub_zero]

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem resample_prior (a : Uses Sᶜ D) (f : C(I → G,ℝ)) :
    resample μ D p S f = prior μ S f := by
  ext x
  rw [resample_apply,mul_comm D f,prior_product _ _ a,prior_const _ _ a,
    ContinuousMap.mul_apply,mul_div_cancel_right₀ _ (p x).ne']

theorem LocalCost.haar_le_cost (h : LocalCost D S K) (f : C(I → G,ℝ)) :
    exp (-K) * mean μ D (haarLoss μ S f) ≤ costOfUpdate μ D p S f := by
  obtain ⟨E,b,j,l⟩ := h.majorant p
  have q (x) := (p x).trans_le (j x)
  have v : (∫ x, E x ∂μ) * costOfUpdate μ E q S f ≤
      exp K * ((∫ x, D x ∂μ) * costOfUpdate μ D p S f) :=
    update_compare μ E D q p l S f
  rw [cost_eq_mean μ q,resample_prior μ q b,mean_scaled μ E q] at v
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (partition_pos μ D p)
  rw [mean_scaled μ D p,mul_left_comm]
  apply le_trans _ v
  let t := haarLoss μ S f
  apply integral_mono (int_cont μ (D*t)) (int_cont μ (E*t))
  exact fun x => mul_le_mul_of_nonneg_right (j x)
    (show 0 ≤ t x from mul_self_nonneg ((f - prior μ S f) x))


variable {B : Finset I} {k : ℕ} {f : C(I → G,ℝ)}

def reverseTest (B : Finset I) (k : ℕ) (K : ℝ) (f : C(I → G,ℝ)) :=
  (k:ℝ) • (f*f) - exp (-K) • ∑ i ∈ B, haarLoss μ {i} f

include p
omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem reverse_test_iff (B : Finset I) (k : ℕ) (K : ℝ) (f : C(I → G,ℝ)) :
    (0 ≤ ∫ x, D x * reverseTest μ B k K f x ∂μ) ↔
      exp (-K) * ∑ i ∈ B, mean μ D (haarLoss μ {i} f) ≤ k * mean μ D (f*f) := by
  change 0 ≤ ∫ x, (D * reverseTest μ B k K f) x ∂μ ↔ _
  rw [← mean_scaled μ D p,mul_nonneg_iff_of_pos_left (partition_pos μ D p),
    reverseTest,map_sub,map_smul,map_smul,map_sum,smul_eq_mul,smul_eq_mul,sub_nonneg]

theorem lower_influences (B : Finset I) (f : C(I → G,ℝ)) :
    influences μ p B f ≤ ∑ i ∈ B, mean μ D (haarLoss μ {i} f) :=
  Finset.sum_le_sum (fun _ _ => cost_le_haar μ p _ _)

variable [DecidableEq I]

theorem product_test (a : ∀ i ∈ B, LocalRatio D {i} {i})
    (l : ∀ i ∈ B, LocalCost D {i} K) (e : LocalSum B k f) :
    0 ≤ ∫ x, D x * reverseTest μ B k K f x ∂μ := by
  apply (reverse_test_iff μ p B k K f).mpr
  rw [Finset.mul_sum]
  apply le_trans _ ((reverse_tensorization μ p a e).trans _)
  · exact Finset.sum_le_sum (fun i hi => (l i hi).haar_le_cost μ p f)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  exact sub_le_self _ (mul_self_nonneg _)

theorem mixture_lower (a : ∀ g : C(I → G,ℝ), LocalSum B k g →
    0 ≤ ∫ x, D x * reverseTest μ B k K g x ∂μ) (e : LocalSum B k f) :
    exp (-K) * ∑ i ∈ B, mean μ D (haarLoss μ {i} f) ≤ k * costOfUpdate μ D p B f := by
  have b := resample_outside μ D p B f
  have t := (reverse_test_iff μ p _ _ _ _).mp (a _ (e.subtract b))
  rw [cost_eq_mean]
  apply le_trans _ t
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have r := prior_const μ {i} (b.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hi)))
  simp only [haarLoss,fluctuation,map_sub,r,sub_sub_sub_cancel_right]

theorem mixture_bound (a : ∀ g : C(I → G,ℝ), LocalSum B k g →
    0 ≤ ∫ x, D x * reverseTest μ B k K g x ∂μ) (e : LocalSum B k f) :
    exp (-K) * influences μ p B f ≤ k * costOfUpdate μ D p B f :=
  (mul_le_mul_of_nonneg_left (lower_influences μ p _ _) (exp_pos _).le).trans
    (mixture_lower μ p a e)


end
end Theory.WilsonResampling
