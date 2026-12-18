import math.ProductLimits
import math.ProductSupport

/-!
# Independent products with no closedness hypothesis

Restrict attention to the directions bounded by each requested marginal.
Conditioning on either side keeps every table with those marginals in the
corresponding tensor subspace. There every supporting functional is
nonnegative on the product, and one that vanishes there vanishes on
the entire subspace. The product therefore belongs to the actual cone.
-/
namespace Theory.JointProducts
open StateCount Apart Products TestCones FiniteMixtures ProductLimits Postselection Set
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System}
  (D : TestsFor A) (R : TestsFor B)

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
end
end Theory.JointProducts
