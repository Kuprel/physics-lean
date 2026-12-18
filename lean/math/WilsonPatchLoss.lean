import math.WilsonComparison

/-!
# Loss of variance on a fixed set of links

Uniform control of the density under local changes gives an estimate
independent of the size of the complement. It applies to mixtures of
product densities, including ones with long-range dependence.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Compare configurations differing on S, with no control required
on changes outside S. -/
def LocalCost (D : C(I → G,ℝ)) (S : Set I) (K : ℝ) :=
  ∀ x y, EqOn x y Sᶜ → D x ≤ exp K * D y

variable {D : C(I → G,ℝ)} {K : ℝ} {S : Set I}

theorem LocalCost.majorant (h : LocalCost D S K) (p : ∀ x, 0 < D x) :
    ∃ E : C(I → G,ℝ), Uses Sᶜ E ∧ (∀ x, D x ≤ E x) ∧ ∀ x, E x ≤ exp K * D x := by
  let F : C((I → G) × (I → G),ℝ) :=
    ⟨fun v => D (mask S v.2 * mask Sᶜ v.1),D.continuous.comp
      (((mask_continuous S).comp continuous_snd).mul
        ((mask_continuous Sᶜ).comp continuous_fst))⟩
  refine ⟨⟨fun x => ‖F.curry x‖,F.curry.continuous.norm⟩,?_,?_,?_⟩
  · intro x y e
    have a : mask Sᶜ x = mask Sᶜ y := by
      funext i
      by_cases b : i ∈ Sᶜ
      · simp only [mask,if_pos b,e b]
      simp only [mask,if_neg b]
    change ‖F.curry x‖ = ‖F.curry y‖
    congr 1
    ext z
    change D (_ * mask Sᶜ x) = D (_ * mask Sᶜ y)
    rw [a]
  · intro x
    have t : mask S x * mask Sᶜ x = x := by
      ext i
      by_cases a : i ∈ S <;> simp [mask,a]
    have a := (F.curry x).norm_coe_le_norm x
    change ‖D (mask S x * mask Sᶜ x)‖ ≤ ‖F.curry x‖ at a
    rw [t,Real.norm_of_nonneg (p x).le] at a
    exact a
  · intro x
    apply (F.curry x).norm_le_of_nonempty.mpr
    intro z
    change ‖D (mask S z * mask Sᶜ x)‖ ≤ _
    rw [Real.norm_of_nonneg (p _).le]
    apply h
    intro i hi
    simp [mask,show i ∉ S from hi]


variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (p : ∀ x, 0 < D x)

/-- Shared links can be held fixed in both conditional variances. -/
theorem LocalCost.loss (h : LocalCost D S K) {F : Set I} (o : S ⊆ Fᶜ)
    {f : C(I → G,ℝ)} (a : Uses (S ∪ F) f) :
    exp (-K) * costOfUpdate μ D p Fᶜ f ≤ costOfUpdate μ D p S f := by
  obtain ⟨E,b,u,l⟩ := h.majorant p
  have q (x) := (p x).trans_le (u x)
  have e : LocalRatio E S (S ∪ F) := by
    intro x y _
    refine ⟨E x / E y,div_pos (q x) (q y),fun z => ?_⟩
    rw [b.fixed,b.fixed,div_mul_cancel₀ _ (q _).ne']
  exact comparison_at_cut μ E D q p o e u l a

theorem total_cost (f : C(I → G,ℝ)) :
    costOfUpdate μ D p univ f = (covariance μ D p).pair f f := by
  let a := resample μ D p univ f
  have z : a = a 1 • (1 : C(I → G,ℝ)) := by
    ext x
    rw [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact resample_outside μ D p univ f x 1 fun _ h => (h trivial).elim
  let v := covariance μ D p
  have k (g) : v.pair g a = 0 := by
    rw [z]
    exact pair_constant μ D p _ _
  change v.pair (f-a) (f-a) = v.pair f f
  rw [map_sub (v.pair (f-a)),k,sub_zero,v.symm,map_sub,k,sub_zero]

theorem LocalCost.local_loss (h : LocalCost D S K) {f : C(I → G,ℝ)}
    (a : Uses S f) :
    exp (-K) * (covariance μ D p).pair f f ≤ costOfUpdate μ D p S f := by
  simpa only [compl_empty,total_cost] using h.loss μ p (F := ∅) (by simp)
    (a.mono subset_union_left)


/-- No observable of the complement can predict the entire fluctuation
on S. The factor does not depend on the predictor. -/
theorem LocalCost.correlation (h : LocalCost D S K) {f g : C(I → G,ℝ)}
    (u : Uses S f) (w : Uses Sᶜ g) :
    let v := covariance μ D p
    (v.pair f g)^2 ≤ (1 - exp (-K)) * v.pair f f * v.pair g g := by
  intro v
  let a := resample μ D p S f
  have t : v.pair a a = v.pair f a :=
    pair_preserved μ D p S f (resample_outside μ D p S f)
  have q : v.pair a a ≤ (1 - exp (-K)) * v.pair f f := by
    have b : exp (-K) * v.pair f f ≤ v.pair (f-a) (f-a) := h.local_loss μ p u
    simp only [map_sub,LinearMap.sub_apply,v.symm a f] at b
    linarith only [t,b]
  have e : v.pair a g = v.pair f g := pair_preserved μ D p S f w
  rw [← e]
  exact (v.square a g).trans (mul_le_mul_of_nonneg_right q (v.nonneg g))


/-- Local likelihood ratios multiply only over the changed coordinates. -/
theorem local_product {J : Type*} [Fintype J] (s : Finset J) (u v : J → ℝ)
    (z : ∀ i, 0 ≤ u i) (l : ∀ i ∈ s, u i ≤ exp K * v i)
    (h : ∀ i ∉ s, u i = v i) :
    ∏ i, u i ≤ exp (s.card * K) * ∏ i, v i := by
  calc
    _ ≤ ∏ i, (if i ∈ s then exp K else 1) * v i := by
      apply Finset.prod_le_prod (fun i _ => z i)
      intro i _
      by_cases b : i ∈ s
      · rw [if_pos b]
        exact l i b
      rw [if_neg b,one_mul,h i b]
    _ = _ := by
      rw [Finset.prod_mul_distrib,← Finset.prod_filter,
        show Finset.univ.filter (fun i => i ∈ s) = s by ext; simp,
        Finset.prod_const,exp_nat_mul]


end
end Theory.WilsonResampling
