import math.JointProducts
import math.PositiveProducts

namespace Theory.JointProducts
open StateCount Apart Products TestCones FiniteMixtures ProductLimits Postselection Set
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System} (T : LocalTomography A B P)
  (D : TestsFor A) (R : TestsFor B)

def swap : LocalTomography B A P where
  table := (TensorProduct.comm ℝ A.Space B.Space).toLinearMap ∘ₗ T.table
  separates := fun _ hx _ hy he =>
    T.separates hx hy ((TensorProduct.comm ℝ A.Space B.Space).injective he)

theorem slice_in (hc : Conditions T D.weight D.tests) {z} (hz : z ∈ P.cone)
    {b} (hb : slice (T.table z) D.weight.total ∈ ideal b) (e : Module.Dual ℝ A.Space) :
    slice (T.table z) e ∈ ideal b := by
  have he : e ∈ Submodule.span ℝ D.tests := by rw [span_tests _ D.separates]; trivial
  induction he using Submodule.span_induction with
  | mem f hf =>
    exact dominated (hc z hz f hf).1 (by rw [← map_sub]; exact (hc z hz f hf).2) hb
  | zero => rw [map_zero]; exact (ideal b).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (ideal b).add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact (ideal b).smul_mem r hx

theorem proj_table (hc : Conditions T D.weight D.tests)
    (hd : Conditions (swap T) R.weight R.tests)
    {a x : A.Space} {b y : B.Space} {z} (hx : x ∈ ideal a) (hy : y ∈ ideal b)
    (hz : Marginals T D.weight R.weight D.tests x y z) :
    TensorProduct.map (proj a) (proj b) (T.table z) = T.table z := by
  have hl : slice ((swap T).table z) R.weight.total = x := by
    apply recognized D
    intro e he
    exact (read_swap (T.table z) e R.weight.total).symm.trans (hz.2.1 e he)
  apply slice_ext
  apply LinearMap.ext
  intro e
  rw [slice_map,proj_fixes (slice_in T D hc hz.1 (hz.2.2.symm ▸ hy) _)]
  apply recognized R
  intro f _
  rw [read_swap _ (e ∘ₗ proj a),read_swap _ e]
  change e (proj a (slice ((swap T).table z) f)) = _
  rw [proj_fixes (slice_in (swap T) R hd hz.1 (hl.symm ▸ hx) _)]
  rfl

theorem supported_products (hc : Conditions T D.weight D.tests)
    (hd : Conditions (swap T) R.weight R.tests)
    (hm : Compatible T D.weight R.weight D.tests) : ProductPreparations T := by
  intro a ha b hb
  let p := TensorProduct.map (proj a) (proj b)
  let K := (T.table '' P.cone) ∩ {t | p t = t}
  suffices a ⊗ₜ[ℝ] b ∈ K from this.1
  have hcv : Convex ℝ K := by
    rintro _ ⟨⟨x,hx,rfl⟩,ex⟩ _ ⟨⟨y,hy,rfl⟩,ey⟩ r s hr hs _
    refine ⟨⟨r • x + s • y,P.plus (P.scale hx r hr) (P.scale hy s hs),?_⟩,?_⟩
    · rw [map_add,map_smul,map_smul]
    · change p (r • T.table x + s • T.table y) = _
      rw [map_add,map_smul,map_smul,show p _ = _ from ex,show p _ = _ from ey]
  have hsc : ∀ x ∈ K, ∀ r : ℝ, 0 ≤ r → r • x ∈ K := by
    rintro _ ⟨⟨x,hx,rfl⟩,he⟩ r hr
    refine ⟨⟨_,P.scale hx r hr,map_smul T.table _ _⟩,?_⟩
    change p (r • T.table x) = _
    rw [map_smul,show p _ = _ from he]
  refine ProductSupport.inside hcv ⟨⟨0,P.zero,map_zero _⟩,map_zero p⟩ hsc ?_
  intro L hL
  have hp (x) (hx : x ∈ A.cone) (hi : x ∈ ideal a)
      (y) (hy : y ∈ B.cone) (hj : y ∈ ideal b) : 0 ≤ L (x ⊗ₜ[ℝ] y) := by
    by_cases hn : x = 0
    · simp [hn]
    by_cases hn' : y = 0
    · simp [hn']
    obtain ⟨u,hu,eu⟩ := normalize D.weight hx hn
    obtain ⟨v,hv,ev⟩ := normalize R.weight hy hn'
    have hr := D.weight.pos x hx hn
    have hs := R.weight.pos y hy hn'
    have hia := unscale hi eu hr
    obtain ⟨r,hr',hvb,_⟩ := unscale hj ev hs
    have huv : 0 ≤ L (u ⊗ₜ[ℝ] v) := by
      refine nonneg_on_product (R := R) hu hv hc L ?_
      intro w hw
      obtain ⟨z,hz⟩ := hm u hu w hw.1
      have hiw : w ∈ ideal b := ideal_scale b hr' (ideal_mono hvb hw.2)
      exact ⟨z,hz,hL _ ⟨⟨z,hz.1,rfl⟩,proj_table T D R hc hd hia hiw hz⟩⟩
    rw [eu,ev,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    exact mul_nonneg hr.le (mul_nonneg hs.le huv)
  refine ⟨hp a ha (self_ideal ha) b hb (self_ideal hb),?_⟩
  intro h0 t ht
  exact (congrArg L ht.2).symm.trans (vanish_on_table ha hb L hp h0 t)

/-- Filtering on actual test outcomes in both labs is sufficient.
No cone is assumed closed or characterized by all positive readings. -/
theorem products {I J : Type*} (ho : Odds T D.tests R.tests)
    (h : Retain T D R) (h' : Retain (swap T) R D)
    (d : SeparateLabs T D.weight R.weight D.tests I J) : ProductPreparations T := by
  have hr : Odds (swap T) R.tests D.tests := by
    intro z hz f hf e he
    exact (read_swap (T.table z) e f) ▸ ho z hz e he f hf
  exact supported_products T D R (conditions T D R h ho) (conditions (swap T) R D h' hr)
    (compatible_of_labs T _ _ _ d)
end
end Theory.JointProducts
