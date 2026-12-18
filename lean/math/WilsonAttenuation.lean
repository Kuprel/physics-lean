import math.WilsonContrast

/-!
# Loss of information across many disjoint sets of links

If averaging over any one patch with Haar measure annihilates an
observable, a product update attenuates its mean square by one factor
per patch. No condition is imposed on the other links.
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

variable {S T : Set I} {K : ℝ} {f g : C(I → G,ℝ)}

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem prior_exchange (a : Disjoint S T) (f : C(I → G,ℝ)) :
    prior μ S (prior μ T f) = prior μ T (prior μ S f) := by
  ext x
  let H (w z : I → G) := f (mask T z * (mask S w * x))
  have c : Continuous H.uncurry := f.continuous.comp
    (((mask_continuous T).comp continuous_snd).mul
      (((mask_continuous S).comp continuous_fst).mul continuous_const))
  simp only [prior_apply]
  rw [integral_integral_swap_of_hasCompactSupport (f := H) c (HasCompactSupport.of_compactSpace _)]
  have b (w z : I → G) : mask T z * mask S w = mask S w * mask T z := by
    ext i
    by_cases h : i ∈ S
    · simp [mask,show i ∉ T from Set.disjoint_left.mp a h]
    simp [mask,h]
  simp only [H,← mul_assoc,b]

def relative (S : Set I) : C(I → G,ℝ) :=
  ⟨fun x => D x / prior μ S D x,
    D.continuous.div (prior μ S D).continuous (fun x => (prior_pos μ S p x).ne')⟩

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem relative_support (a : LocalRatio D S S) : Uses S (relative μ p S) := by
  intro x y e
  have b := dual_support μ p a (show Uses S (1 : C(I → G,ℝ)) from fun _ _ _ => rfl) x y e
  simp only [dual,ContinuousMap.coe_mk,ContinuousMap.one_apply,mul_one] at b
  simpa only [relative,ContinuousMap.coe_mk,inv_div] using congrArg Inv.inv b


omit [μ.IsMulLeftInvariant] in
theorem relative_resample (S : Set I) (f : C(I → G,ℝ)) :
    resample μ D p S f = prior μ S (f * relative μ p S) := by
  have b : f * relative μ p S * prior μ S D = D * f := by
    ext x
    change f x * (D x / prior μ S D x) * prior μ S D x = D x * f x
    rw [mul_assoc,div_mul_cancel₀ _ (prior_pos μ S p x).ne',mul_comm]
  ext x
  rw [resample_apply,div_eq_iff (prior_pos μ S p x).ne',← ContinuousMap.mul_apply,
    ← prior_product μ S (prior_outside μ S D),b]

omit [μ.IsMulLeftInvariant] in
theorem mixed_exchange (a : Disjoint S T) (b : LocalRatio D S S) (f : C(I → G,ℝ)) :
    prior μ T (resample μ D p S f) = resample μ D p S (prior μ T f) := by
  have h : Uses Tᶜ (relative μ p S) :=
    (relative_support μ p b).mono (fun _ e => Set.disjoint_left.mp a e)
  rw [relative_resample,prior_exchange μ a.symm,prior_product μ T h,relative_resample]

theorem square_split (S : Set I) (f : C(I → G,ℝ)) :
    let g := resample μ D p S f
    mean μ D (g*g) + costOfUpdate μ D p S f = mean μ D (f*f) := by
  intro g
  have h : mean μ D (g*g) = mean μ D (f*g) := by
    rw [show g*g = resample μ D p S (f*g) from
      (resample_product μ D p S f (resample_outside μ D p S f)).symm,mean_resample]
  rw [cost_eq_mean]
  change mean μ D (g*g) + mean μ D ((f-g)*(f-g)) = _
  simp only [sub_mul,mul_sub,map_sub,mul_comm g f,h]
  ring

theorem patch_attenuation (l : LocalCost D S K) (z : prior μ S f = 0) :
    let g := resample μ D p S f
    mean μ D (g*g) ≤ (1-exp (-K)) * mean μ D (f*f) := by
  have u := l.haar_le_cost μ p f
  simp only [haarLoss,fluctuation,z,sub_zero] at u
  dsimp only
  linarith only [u,square_split μ p S f]


section
variable {J : Type*} {s : J → Set I} {B : Finset J} {W : Set I}

theorem patch_power (k : 0 ≤ K) (d : Pairwise fun i j => Disjoint (s i) (s j))
    (a : ∀ i ∈ B, LocalRatio D (s i) (s i)) (l : ∀ i ∈ B, LocalCost D (s i) K)
    (z : ∀ i ∈ B, prior μ (s i) f = 0) (w : ∀ i ∈ B, s i ⊆ W) :
    let g := resample μ D p W f
    mean μ D (g*g) ≤ (1-exp (-K))^B.card * mean μ D (f*f) := by
  induction B using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    exact le_of_le_of_eq (le_add_of_nonneg_right ((covariance μ D p).nonneg _))
      (square_split μ p W f)
  | @insert i B bi ih =>
    have u := Finset.mem_insert_self i B
    have j (t) (ht : t ∈ B) : t ∈ insert i B := Finset.mem_insert_of_mem ht
    let F := resample μ D p (s i) f
    have y (t : J) (ht : t ∈ B) : prior μ (s t) F = 0 := by
      have n : i ≠ t := fun e => bi (e ▸ ht)
      unfold F
      rw [mixed_exchange μ p (d n) (a i u),z t (j t ht),map_zero]
    have e := ih (fun t h => a t (j t h)) (fun t h => l t (j t h)) y
      (fun t h => w t (j t h))
    dsimp only [F] at e ⊢
    rw [resample_nested μ D p (w i u)] at e
    rw [Finset.card_insert_of_notMem bi,pow_succ,mul_assoc]
    have b := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr k))
    exact e.trans (mul_le_mul_of_nonneg_left
      (patch_attenuation μ p (l i u) (z i u)) (pow_nonneg b _))

end


def retentionTest (r : ℝ) (f g : C(I → G,ℝ)) :=
  r • (f*f) - (2:ℝ) • (f*g) + g*g

theorem retention_iff (W : Set I) (r : ℝ) (f : C(I → G,ℝ)) :
    let u := resample μ D p W f
    mean μ D (u*u) ≤ r * mean μ D (f*f) ↔ ∀ g, Uses Wᶜ g →
      0 ≤ ∫ x, D x * retentionTest r f g x ∂μ := by
  intro u
  have b (g) (e : Uses Wᶜ g) :
      (0 ≤ ∫ x, D x * retentionTest r f g x ∂μ) ↔
      mean μ D (u*u) ≤ r * mean μ D (f*f) + mean μ D ((u-g)*(u-g)) := by
    have h : mean μ D (u*g) = mean μ D (f*g) := by
      unfold u
      rw [← resample_product μ D p W f e,mean_resample]
    change 0 ≤ ∫ x, (D * retentionTest r f g) x ∂μ ↔ _
    rw [← mean_scaled μ D p,mul_nonneg_iff_of_pos_left (partition_pos μ D p)]
    simp only [retentionTest,map_add,map_sub,map_smul,smul_eq_mul,sub_mul,mul_sub,
      mul_comm g u,h]
    constructor <;> intro v <;> linarith only [v]
  constructor
  · intro a g e
    exact (b g e).mpr (a.trans (le_add_of_nonneg_right (mean_square μ D p _)))
  intro a
  have v := resample_outside μ D p W f
  simpa only [sub_self,mul_zero,map_zero,add_zero] using (b u v).mp (a _ v)

theorem retention_loss (W : Set I) {r : ℝ} (e : ∀ g, Uses Wᶜ g →
    0 ≤ ∫ x, D x * retentionTest r f g x ∂μ) :
    (1-r) * mean μ D (f*f) ≤ costOfUpdate μ D p W f := by
  linarith only [(retention_iff μ p W r f).mpr e,square_split μ p W f]


end
end Theory.WilsonResampling
