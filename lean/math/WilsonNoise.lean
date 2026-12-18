import math.WilsonPatchLoss

/-!
# Independent link noise on many disjoint patches

For a sum of local readings, the cost is controlled by the largest
individual patch. The lower estimate for the variance survives mixing
even if the locations of the product laws are strongly correlated.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {D : C(I → G,ℝ)} {K : ℝ} {S : Set I} (p : ∀ x, 0 < D x)

def haarVariance (f : C(I → G,ℝ)) :=
  let v := covariance μ 1 (fun _ => zero_lt_one)
  v.pair f f

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem mean_haar (f : C(I → G,ℝ)) : mean μ 1 f = ∫ x, f x ∂μ := by
  have b := mean_scaled μ 1 (fun _ => zero_lt_one) f
  simpa using b

include p in
theorem outside_mean (b : Uses Sᶜ D) {f : C(I → G,ℝ)} (u : Uses S f) :
    mean μ D f = mean μ 1 f := by
  have a := independent μ 1 (fun _ => zero_lt_one) S (constant_ratio S) u b
  change mean μ 1 (f*D) - mean μ 1 f * mean μ 1 D = 0 at a
  rw [mul_comm f D,mean_haar,mean_haar μ D] at a
  apply mul_left_cancel₀ (partition_pos μ D p).ne'
  rw [mean_scaled μ D p,mul_comm _ (mean μ 1 f)]
  exact sub_eq_zero.mp a

theorem outside_variance (b : Uses Sᶜ D) {f : C(I → G,ℝ)} (u : Uses S f) :
    (covariance μ D p).pair f f = haarVariance μ f := by
  have a : Uses S (f*f) := fun x y h => by simp only [ContinuousMap.mul_apply,u _ _ h]
  change mean μ D (f*f) - mean μ D f * mean μ D f = _
  rw [outside_mean μ p b a,outside_mean μ p b u]
  rfl

theorem LocalCost.floor (e : LocalCost D S K) {f : C(I → G,ℝ)} (u : Uses S f) :
    exp (-K) * haarVariance μ f ≤ (covariance μ D p).pair f f := by
  obtain ⟨E,b,j,l⟩ := e.majorant p
  have q (x) := (p x).trans_le (j x)
  have v := variance_compare μ E D q p l f
  have a := integral_mono (int_cont μ D) (int_cont μ E) j
  have r := mul_le_mul_of_nonneg_right a ((covariance μ E q).nonneg f)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),← outside_variance μ q b u]
  apply le_of_mul_le_mul_left _ (partition_pos μ D p)
  rw [mul_left_comm]
  exact r.trans v


section
variable {J : Type*} [Fintype J] {s : J → Set I} {φ : J → C(I → G,ℝ)}
  {g : C(I → G,ℝ)}

/-- The bound is unchanged if one subtracts any predictor depending
only on the remaining links. -/
theorem independent_floor (ind : ∀ i, LocalRatio D (s i) (s i))
    (b : ∀ i, LocalCost D (s i) K) (d : Pairwise (fun i j => Disjoint (s i) (s j)))
    (u : ∀ i, Uses (s i) (φ i)) (w : ∀ i, Uses (s i)ᶜ g) :
    let v := covariance μ D p
    exp (-K) * ∑ i, haarVariance μ (φ i) ≤
      v.pair ((∑ i, φ i) - g) ((∑ i, φ i) - g) := by
  intro v
  let f := ∑ i, φ i
  have a (i : J) : v.pair (φ i) f = v.pair (φ i) (φ i) := by
    unfold f
    rw [map_sum,Finset.sum_eq_single i]
    · intro j _ h
      exact independent μ D p (s i) (ind i) (u i)
        ((u j).mono (fun x e c => Set.disjoint_left.mp (d h.symm) c e))
    · simp
  have e : v.pair f f = ∑ i, v.pair (φ i) (φ i) := by
    calc
      _ = ∑ i, v.pair f (φ i) := map_sum (v.pair f) _ _
      _ = _ := Finset.sum_congr rfl fun i _ => (v.symm _ _).trans (a i)
  have j : v.pair g f = 0 := by
    unfold f
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (v.symm _ _).trans
      (independent μ D p _ (ind i) (u i) (w i))
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun i _ => (b i).floor μ p (u i)))
  change ∑ i, v.pair (φ i) (φ i) ≤ v.pair (f-g) (f-g)
  rw [← e]
  simp only [map_sub,LinearMap.sub_apply,v.symm f g,j,sub_zero,zero_sub,sub_neg_eq_add]
  exact le_add_of_nonneg_right (v.nonneg g)

end



omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
include p in
theorem product_ratio (d : I → G → ℝ) (h : ∀ x, D x = ∏ i, d i (x i))
    (s : Set I) : LocalRatio D s s := by
  intro x y b
  refine ⟨D x / D y,div_pos (p x) (p y),fun z => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (p y).ne']
  simp only [h,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases a : i ∈ s
  · simp only [Pi.mul_apply,b a,mul_comm]
  simp [mask,a]


/-- A lower variance estimate written as linear tests of an
unnormalized density. -/
def varianceTest (f : C(I → G,ℝ)) (a t : ℝ) : C(I → G,ℝ) :=
  (f - t • (1 : C(I → G,ℝ))) * (f - t • (1 : C(I → G,ℝ))) -
    a • (1 : C(I → G,ℝ))

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem variance_test_iff (f : C(I → G,ℝ)) (a : ℝ) :
    a ≤ (covariance μ D p).pair f f ↔
      ∀ t : ℝ, 0 ≤ ∫ x, D x * varianceTest f a t x ∂μ := by
  have e (t : ℝ) :
      0 ≤ ∫ x, D x * varianceTest f a t x ∂μ ↔
        a ≤ (covariance μ D p).pair f f + (t - mean μ D f)^2 := by
    change 0 ≤ ∫ x, (D * varianceTest f a t) x ∂μ ↔ _
    rw [← mean_scaled μ D p,mul_nonneg_iff_of_pos_left (partition_pos μ D p),
      varianceTest,map_sub,map_smul,smul_eq_mul,mean_one μ D p,mul_one,
      centered_eq μ D p,sub_nonneg]
  constructor
  · exact fun h t => (e t).mpr (h.trans (le_add_of_nonneg_right (sq_nonneg _)))
  intro h
  simpa only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
    using (e _).mp (h (mean μ D f))



omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem sum_test {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (P : J → C(I → G,ℝ)) (f : C(I → G,ℝ))
    (h : ∀ j, 0 ≤ ∫ x, P j x * f x ∂μ) :
    0 ≤ ∫ x, (∑ j, w j * P j x) * f x ∂μ := by
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_nonneg
    intro j _
    rw [integral_const_mul]
    exact mul_nonneg (hw j) (h j)
  · intro j _
    exact (int_cont μ (P j * f)).const_mul _

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [Group G] [IsTopologicalGroup G]
    [T2Space G] in
theorem mixture_test {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SFinite ν] (z : Ω → (I → G) → ℝ)
    (e : Integrable (fun x : Ω × (I → G) => z x.1 x.2) (ν.prod μ))
    (f : C(I → G,ℝ)) (h : ∀ u, 0 ≤ ∫ x, z u x * f x ∂μ) :
    0 ≤ ∫ x, (∫ u, z u x ∂ν) * f x ∂μ := by
  have a : Integrable (fun x : Ω × (I → G) => z x.1 x.2 * f x.2) (ν.prod μ) :=
    e.mul_bdd (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm x.2)
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap (f := fun u x => z u x * f x) a]
  exact integral_nonneg h


end
end Theory.WilsonResampling
