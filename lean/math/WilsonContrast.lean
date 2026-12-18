import math.WilsonMixture

/-!
# Independent noise on overlapping supports

A function with zero Haar average in each active link has a dual
test for every positive product density. It pairs to zero with
any function missing even one of those links. This separates
distinct plaquettes even if their boundaries intersect.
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

variable {S T : Set I} {φ f : C(I → G,ℝ)} {K : ℝ}

/-- The highest order component relative to the product Haar measure. -/
structure Contrast (S : Set I) (φ : C(I → G,ℝ)) : Prop where
  localizes : Uses S φ
  active : S.Nonempty
  centered : ∀ i ∈ S, prior μ {i} φ = 0

def dual (S : Set I) (φ : C(I → G,ℝ)) : C(I → G,ℝ) :=
  ⟨fun x => prior μ S D x / D x * φ x,
    (((prior μ S D).continuous.div D.continuous (fun x => (p x).ne')).mul φ.continuous)⟩

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem dual_support (a : LocalRatio D S S) (b : Uses S φ) : Uses S (dual μ p S φ) := by
  intro x y e
  obtain ⟨r,hr,j⟩ := a x y e
  have l : D x = r * D y := by
    have c : mask S (1 : I → G) = 1 := by ext i; simp [mask]
    simpa only [c,one_mul] using j 1
  change prior μ S D x / D x * φ x = prior μ S D y / D y * φ y
  simp only [prior_apply,j,l,b _ _ e,integral_const_mul,mul_div_mul_left _ _ hr.ne']

omit [μ.IsMulRightInvariant] in
theorem dual_mean (S : Set I) (φ f : C(I → G,ℝ)) :
    mean μ D (dual μ p S φ * f) = mean μ (prior μ S D) (φ*f) := by
  have e : D * (dual μ p S φ * f) = prior μ S D * (φ*f) := by
    ext x
    change D x * (prior μ S D x / D x * φ x * f x) = prior μ S D x * (φ x * f x)
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (p x).ne',mul_assoc]
  change (∫ x, (D * (dual μ p S φ * f)) x ∂μ) / (∫ x, D x ∂μ) =
    (∫ x, (prior μ S D * (φ*f)) x ∂μ) / (∫ x, prior μ S D x ∂μ)
  rw [e,prior_integral]


variable {μ}

theorem Contrast.missing (h : Contrast μ S φ) (a : ¬ S ⊆ T) (b : Uses T f) :
    mean μ D (dual μ p S φ * f) = 0 := by
  obtain ⟨i,hi,ht⟩ := Set.not_subset.mp a
  have e : Uses ({i} : Set I)ᶜ (prior μ S D * f) := by
    have v : Uses ({i} : Set I)ᶜ f := b.mono (fun j hj w => ht ((mem_singleton_iff.mp w) ▸ hj))
    have u := (prior_outside μ S D).mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hi))
    intro x y c
    simp only [ContinuousMap.mul_apply,u _ _ c,v _ _ c]
  rw [dual_mean]
  change (∫ x, (prior μ S D * (φ*f)) x ∂μ) / (∫ x, prior μ S D x ∂μ) = 0
  rw [mul_left_comm,← prior_integral μ {i},prior_product μ {i} e,h.centered i hi,zero_mul]
  simp

theorem Contrast.dual_zero (h : Contrast μ S φ) : mean μ D (dual μ p S φ) = 0 := by
  simpa only [mul_one] using h.missing p
    (show ¬ S ⊆ ∅ from fun e => h.active.not_subset_empty e)
    (show Uses ∅ (1 : C(I → G,ℝ)) from fun _ _ _ => rfl)

omit [μ.IsMulRightInvariant] in
theorem Contrast.zero (h : Contrast μ S φ) : mean μ 1 φ = 0 := by
  obtain ⟨i,hi⟩ := h.active
  rw [mean_haar,← prior_integral μ {i},h.centered i hi]
  simp

theorem Contrast.pair (h : Contrast μ S φ) (f : C(I → G,ℝ)) :
    (covariance μ D p).pair (dual μ p S φ) f = mean μ (prior μ S D) (φ*f) := by
  change mean μ D (dual μ p S φ * f) - mean μ D (dual μ p S φ) * mean μ D f = _
  rw [h.dual_zero p,zero_mul,sub_zero,dual_mean]

theorem Contrast.diagonal (h : Contrast μ S φ) :
    (covariance μ D p).pair (dual μ p S φ) φ = haarVariance μ φ := by
  have a : Uses S (φ*φ) := fun x y e => by simp only [ContinuousMap.mul_apply,h.localizes _ _ e]
  rw [h.pair,outside_mean μ (prior_pos μ S p) (prior_outside μ S D) a]
  change _ = mean μ 1 (φ*φ) - mean μ 1 φ * mean μ 1 φ
  rw [h.zero,zero_mul,sub_zero]


omit [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] in
theorem LocalCost.prior_le (a : LocalCost D S K) (x : I → G) :
    prior μ S D x ≤ exp K * D x := by
  have c := D.continuous.comp ((mask_continuous S).mul (continuous_const (y := x)))
  have l := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := μ)
  have b := integral_mono l (integrable_const (exp K * D x))
    (fun z => a _ _ (mask_agree S z x))
  rw [integral_const,probReal_univ,one_smul] at b
  exact b

theorem Contrast.dual_bound (h : Contrast μ S φ) (l : LocalCost D S K) :
    let v := covariance μ D p
    v.pair (dual μ p S φ) (dual μ p S φ) ≤ exp K * haarVariance μ φ := by
  intro v
  rw [← h.diagonal p,h.pair,h.pair,← smul_eq_mul (exp K),← map_smul]
  let A := prior μ S D
  apply le_of_mul_le_mul_left _ (partition_pos μ A (prior_pos μ S p))
  rw [mean_scaled μ A (prior_pos μ S p),mean_scaled μ A (prior_pos μ S p)]
  apply integral_mono (int_cont μ _) (int_cont μ _)
  intro x
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (prior_pos μ S p x).le
  change φ x * (A x / D x * φ x) ≤ exp K * (φ x * φ x)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (p x)).mpr (l.prior_le x)) (mul_self_nonneg _)

theorem Contrast.orthogonal (h : Contrast μ S φ) (a : ¬ S ⊆ T) (b : Uses T f) :
    (covariance μ D p).pair (dual μ p S φ) f = 0 := by
  change mean μ D (dual μ p S φ * f) - mean μ D (dual μ p S φ) * mean μ D f = _
  rw [h.dual_zero p,h.missing p a b,zero_mul,sub_zero]


section
variable {J : Type*} [Fintype J] {s : J → Set I} {ψ : J → C(I → G,ℝ)}
  {g : C(I → G,ℝ)}

/-- Any two supports may overlap, provided neither contains the other.
The predictor may also overlap every support. -/
theorem contrast_floor (ind : ∀ i, LocalRatio D (s i) (s i))
    (l : ∀ i, LocalCost D (s i) K) (d : Pairwise (fun i j => ¬s i ⊆ s j))
    (b : ∀ i, Contrast μ (s i) (ψ i)) (w : ∀ i, ∃ T, ¬s i ⊆ T ∧ Uses T g) :
    let v := covariance μ D p
    exp (-K) * ∑ i, haarVariance μ (ψ i) ≤
      v.pair ((∑ i, ψ i) - g) ((∑ i, ψ i) - g) := by
  intro v
  let u i := dual μ p (s i) (ψ i)
  let f := (∑ i, ψ i) - g
  let z := ∑ i, u i
  have a (i : J) : v.pair (u i) f = haarVariance μ (ψ i) := by
    obtain ⟨T,hT,uT⟩ := w i
    unfold f
    rw [map_sub,(b i).orthogonal p hT uT,sub_zero,map_sum,Finset.sum_eq_single i]
    · exact (b i).diagonal p
    · intro j _ e
      exact (b i).orthogonal p (d e.symm) (b j).localizes
    · simp
  have c (i : J) : v.pair (u i) z ≤ exp K * haarVariance μ (ψ i) := by
    unfold z
    rw [map_sum,Finset.sum_eq_single i]
    · exact (b i).dual_bound p (l i)
    · intro j _ e
      exact (b i).orthogonal p (d e.symm) (dual_support μ p (ind j) (b j).localizes)
    · simp
  have e : v.pair z f = ∑ i, haarVariance μ (ψ i) := by
    rw [v.symm]
    unfold z
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => (v.symm _ _).trans (a i))
  have h : v.pair z z ≤ exp K * v.pair z f := by
    rw [e,Finset.mul_sum]
    change v.pair z (∑ i, u i) ≤ _
    rw [map_sum]
    apply Finset.sum_le_sum
    exact fun i _ => (v.symm _ _).le.trans (c i)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),← e]
  change v.pair z f ≤ exp K * v.pair f f
  apply le_of_mul_le_mul_left _ (exp_pos K)
  have j := v.nonneg (z - exp K • f)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    v.symm f z] at j
  linarith only [h,j]

theorem weighted_floor (ind : ∀ i, LocalRatio D (s i) (s i))
    (l : ∀ i, LocalCost D (s i) K) (d : Pairwise (fun i j => ¬s i ⊆ s j))
    (b : ∀ i, ∃ t : ℝ, Contrast μ (s i) (ψ i - t • (1 : C(I → G,ℝ))))
    (w : ∀ i, ∃ T, ¬s i ⊆ T ∧ Uses T g) (r : J → ℝ) :
    let v := covariance μ D p
    let f := (∑ i, r i • ψ i) - g
    exp (-K) * ∑ i, (r i)^2 * haarVariance μ (ψ i) ≤ v.pair f f := by
  choose t ht using b
  let Y i := r i • (ψ i - t i • (1 : C(I → G,ℝ)))
  let m := ∑ i, (r i * t i)
  let a := g - m • (1 : C(I → G,ℝ))
  have e (i : J) : Contrast μ (s i) (Y i) := by
    refine ⟨?_,(ht i).active,?_⟩
    · intro x y v
      exact congrArg (fun z : ℝ => r i • z) ((ht i).localizes x y v)
    intro j hj
    simp only [Y,map_smul,(ht i).centered j hj,smul_zero]
  have j (i : J) : ∃ T, ¬s i ⊆ T ∧ Uses T a := by
    obtain ⟨T,u,v⟩ := w i
    refine ⟨T,u,?_⟩
    intro x y k
    simp only [a,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,v x y k]
  have y (i : J) : haarVariance μ (Y i) = (r i)^2 * haarVariance μ (ψ i) := by
    let H := covariance μ (1 : C(I → G,ℝ)) (fun _ => zero_lt_one)
    have c (f) : H.pair f 1 = 0 := by
      simpa only [one_smul] using pair_constant μ 1 (fun _ => zero_lt_one) f 1
    change H.pair (Y i) (Y i) = _ * H.pair (ψ i) (ψ i)
    simp only [Y,map_smul,LinearMap.smul_apply,smul_eq_mul,map_sub,LinearMap.sub_apply,c,
      H.symm 1 (ψ i),mul_zero,sub_zero,pow_two,mul_assoc]
  have h := contrast_floor p ind l d e j
  have u : (∑ i, Y i) - a = (∑ i, r i • ψ i) - g := by
    simp only [Y,smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,a,m,
      sub_sub_sub_cancel_right]
  simpa only [y,u] using h


end


end
end Theory.WilsonResampling
