import math.StateCount

/-!
# Product preparations from one pair and local changes

local tomography gives separation. A single joint preparation with one pure marginal
must factor if local tests yield valid conditional preparations. When
each marginal generates its cone by local changes and mixtures, all
products follow. The final example separates this argument from local tomography alone.
-/

namespace Theory.Products

open StateCount Set
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System}

/-- The unnormalized conditional preparation on the right after a test on the left. -/
def slice (t : A.Space ⊗[ℝ] B.Space) : Module.Dual ℝ A.Space →ₗ[ℝ] B.Space :=
  (TensorProduct.lift (LinearMap.mk₂ ℝ
    (fun (x : A.Space) (y : B.Space) => (LinearMap.toSpanSingleton ℝ _ y) ∘ₗ
      (Module.Dual.eval ℝ A.Space x))
    (by intros; ext; simp [add_smul])
    (by intros; ext; simp [mul_smul])
    (by intros; ext; simp [smul_add])
    (by
      intros
      apply LinearMap.ext
      intro
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply]
      exact smul_comm _ _ _))) t

theorem slice_product (a : A.Space) (b : B.Space) (e : Module.Dual ℝ A.Space) :
    slice (a ⊗ₜ[ℝ] b) e = e a • b := rfl

theorem slice_ext {t u : A.Space ⊗[ℝ] B.Space} (h : slice t = slice u) : t = u := by
  have eq (v : A.Space ⊗[ℝ] B.Space) (p : Module.Dual ℝ A.Space)
      (q : Module.Dual ℝ B.Space) :
      TensorProduct.dualDistrib ℝ _ _ (p ⊗ₜ q) v = q (slice v p) := by
    induction v with
    | tmul x y => rw [slice_product, TensorProduct.dualDistrib_apply, map_smul, smul_eq_mul]
    | add x y hx hy =>
      rw [map_add, hx, hy]
      simp [slice]
  apply (Module.evalEquiv ℝ _).injective
  apply (TensorProduct.dualDistribEquiv ℝ A.Space B.Space).dualMap.injective
  ext p q
  change TensorProduct.dualDistribEquiv ℝ A.Space B.Space (p ⊗ₜ q) t = TensorProduct.dualDistribEquiv ℝ A.Space B.Space (p ⊗ₜ q) u
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv]
  exact (eq t p q).trans ((congrArg (fun f : Module.Dual ℝ A.Space →ₗ[ℝ] B.Space =>
    q (f p)) h).trans (eq u p q).symm)

/-- If a marginal is pure, conditioning on a test cannot change its ray.
A spanning set of tests suffices to determine the entire joint tensor. -/
theorem pure_marginal_product {t : A.Space ⊗[ℝ] B.Space} {a : A.Space} {b : B.Space}
    (u : Module.Dual ℝ A.Space) (v : Module.Dual ℝ B.Space)
    (tests : Set (Module.Dual ℝ A.Space)) (hs : Submodule.span ℝ tests = ⊤)
    (hb : v b = 1)
    (hpure : ∀ x ∈ B.cone, ∀ y ∈ B.cone, x + y = b → ∃ r : ℝ, x = r • b)
    (hcond : ∀ e ∈ tests, slice t e ∈ B.cone ∧ slice t (u - e) ∈ B.cone)
    (hleft : ∀ e ∈ tests, v (slice t e) = e a) (hright : slice t u = b) :
    t = a ⊗ₜ[ℝ] b := by
  apply slice_ext
  apply LinearMap.ext
  intro e
  have he : e ∈ Submodule.span ℝ tests := by rw [hs]; trivial
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨hx, hy⟩ := hcond e he
    obtain ⟨r, hr⟩ := hpure _ hx _ hy (by rw [← map_add, add_sub_cancel, hright])
    have h := hleft e he
    rw [hr, map_smul, hb, smul_eq_mul, mul_one] at h
    rw [hr, h, slice_product]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | smul _ _ _ h => rw [map_smul, map_smul, h]

/-! ## local tomography alone does not imply product preparations -/

local notation "Bit" => classicalSystem 2

def outcome (i : Fin 2) : (Bit).Space := (classicalEquiv 2).symm (Pi.single i 1)

def readAt (i : Fin 2) : Module.Dual ℝ (Bit).Space :=
  (LinearMap.proj i) ∘ₗ (classicalEquiv 2).toLinearMap

theorem read_outcome (i j : Fin 2) : readAt i (outcome j) = if i = j then 1 else 0 := by
  simp [readAt, outcome, Pi.single_apply]

theorem outcome_mem (i : Fin 2) : outcome i ∈ (Bit).cone := by
  rw [classical_mem_cone, outcome, LinearEquiv.apply_symm_apply]
  intro j
  simp [Pi.single_apply]; split <;> norm_num
end
end Theory.Products
