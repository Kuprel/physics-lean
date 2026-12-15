import FromAxioms.ProductLimits
import FromAxioms.ProductSupport

/-!
# Independent products with no closedness hypothesis

Restrict attention to the directions bounded by each requested marginal.
Conditioning on either side keeps every table with those marginals in the
corresponding tensor subspace. There every supporting functional is
nonnegative on the product, and one that vanishes there vanishes on
the entire subspace. The product therefore belongs to the actual cone.
-/
namespace FromAxioms.JointProducts
open StateCount Apart Products TestCones FiniteMixtures ProductLimits Postselection Set
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System} (T : LocalTomography A B P)
  (D : TestsFor A) (R : TestsFor B)

def swap : LocalTomography B A P where
  table := (TensorProduct.comm ℝ A.Space B.Space).toLinearMap ∘ₗ T.table
  separates := fun _ hx _ hy he =>
    T.separates hx hy ((TensorProduct.comm ℝ A.Space B.Space).injective he)

theorem read_swap (t : A.Space ⊗[ℝ] B.Space) (e : Module.Dual ℝ A.Space)
    (f : Module.Dual ℝ B.Space) :
    f (slice t e) = e (slice (TensorProduct.comm ℝ A.Space B.Space t) f) := by
  induction t with
  | zero => simp [slice]
  | tmul x y => simp [slice_product,mul_comm]
  | add x y hx hy => simp [slice] at hx hy ⊢; rw [hx,hy]

def proj (a : A.Space) : A.Space →ₗ[ℝ] A.Space :=
  (ideal a).subtype ∘ₗ (ideal a).subtype.leftInverse

theorem proj_mem (a x : A.Space) : proj a x ∈ ideal a :=
  ((ideal a).subtype.leftInverse x).property

theorem proj_fixes {a x : A.Space} (hx : x ∈ ideal a) : proj a x = x := by
  let y : ideal a := ⟨x,hx⟩
  change (ideal a).subtype ((ideal a).subtype.leftInverse ((ideal a).subtype y)) = x
  rw [LinearMap.leftInverse_apply_of_inj (Submodule.ker_subtype _)]
  rfl

theorem slice_map (p : A.Space →ₗ[ℝ] A.Space) (q : B.Space →ₗ[ℝ] B.Space)
    (t : A.Space ⊗[ℝ] B.Space) (e : Module.Dual ℝ A.Space) :
    slice (TensorProduct.map p q t) e = q (slice t (e ∘ₗ p)) := by
  induction t with
  | zero => simp [slice]
  | tmul x y => simp [slice_product]
  | add x y hx hy => simp [slice] at hx hy ⊢; rw [hx,hy]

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


theorem vanish {a x : A.Space} (ha : a ∈ A.cone) (f : Module.Dual ℝ A.Space)
    (hf : ∀ w ∈ A.cone, w ∈ ideal a → 0 ≤ f w) (h0 : f a = 0) (hx : x ∈ ideal a) :
    f x = 0 := by
  obtain ⟨r,_,hm,hp⟩ := show x ∈ ideal a from hx
  have hr := (ideal a).smul_mem r (self_ideal ha)
  have h := hf _ hm ((ideal a).sub_mem hr hx)
  have k := hf _ hp ((ideal a).add_mem hr hx)
  rw [map_sub,map_smul,h0,smul_zero,zero_sub] at h
  rw [map_add,map_smul,h0,smul_zero,zero_add] at k
  exact (neg_nonneg.mp h).antisymm k

theorem vanish_on_table {a : A.Space} {b : B.Space} (ha : a ∈ A.cone) (hb : b ∈ B.cone)
    (L : Module.Dual ℝ (A.Space ⊗[ℝ] B.Space))
    (hp : ∀ x ∈ A.cone, x ∈ ideal a → ∀ y ∈ B.cone, y ∈ ideal b → 0 ≤ L (x ⊗ₜ[ℝ] y))
    (h0 : L (a ⊗ₜ[ℝ] b) = 0) (t : A.Space ⊗[ℝ] B.Space) :
    L (TensorProduct.map (proj a) (proj b) t) = 0 := by
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    have hf (v) (hv : v ∈ B.cone) (hi : v ∈ ideal b) : L (proj a x ⊗ₜ[ℝ] v) = 0 :=
      vanish ha (L ∘ₗ (TensorProduct.mk ℝ A.Space B.Space).flip v)
        (fun u hu hj => hp u hu hj v hv hi)
        (vanish hb (L ∘ₗ TensorProduct.mk ℝ A.Space B.Space a)
          (hp a ha (self_ideal ha)) h0 hi) (proj_mem a x)
    exact vanish hb (L ∘ₗ TensorProduct.mk ℝ A.Space B.Space (proj a x))
      (fun v hv hi => (hf v hv hi).ge) (hf b hb (self_ideal hb)) (proj_mem b y)

theorem unscale {x y a : A.Space} {r : ℝ} (h : x ∈ ideal a) (he : x = r • y)
    (hr : 0 < r) : y ∈ ideal a := by
  have hu := (ideal a).smul_mem r⁻¹ h
  rwa [he,inv_smul_smul₀ hr.ne'] at hu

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
end FromAxioms.JointProducts
