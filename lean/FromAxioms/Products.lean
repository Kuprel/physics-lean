import FromAxioms.StateCount

/-!
# Product preparations from one pair and local changes

local tomography gives separation. A single joint preparation with one pure marginal
must factor if local tests yield valid conditional preparations. When
each marginal generates its cone by local changes and mixtures, all
products follow. The final example separates this argument from local tomography alone.
-/

namespace FromAxioms.Products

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
    | zero => simp [slice]
    | tmul x y => rw [slice_product, TensorProduct.dualDistrib_apply, map_smul, smul_eq_mul]
    | add x y hx hy =>
      rw [map_add, hx, hy]
      simp [slice]
  apply (Module.evalEquiv ℝ _).injective
  apply (TensorProduct.dualDistribEquiv ℝ A.Space B.Space).dualMap.injective
  ext p q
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

/-- If a single pair with these marginals can be prepared, independent local
changes and mixtures suffice when the two orbits generate the cones. -/
theorem products_of_orbits (T : LocalTomography A B P) {a : A.Space} {b : B.Space}
    (U : Set (A.Space →ₗ[ℝ] A.Space)) (W : Set (B.Space →ₗ[ℝ] B.Space))
    (ha : ∀ x ∈ A.cone, ∃ (n : ℕ) (f : Fin n → A.Space →ₗ[ℝ] A.Space) (p : Fin n → ℝ),
      (∀ i, f i ∈ U ∧ 0 ≤ p i) ∧ x = ∑ i, p i • f i a)
    (hb : ∀ y ∈ B.cone, ∃ (n : ℕ) (g : Fin n → B.Space →ₗ[ℝ] B.Space) (q : Fin n → ℝ),
      (∀ i, g i ∈ W ∧ 0 ≤ q i) ∧ y = ∑ i, q i • g i b)
    (hloc : ∀ f ∈ U, ∀ g ∈ W, ∀ z ∈ P.cone, ∃ w ∈ P.cone,
      T.table w = TensorProduct.map f g (T.table z))
    {z : P.Space} (hz : z ∈ P.cone) (ht : T.table z = a ⊗ₜ[ℝ] b) :
    ProductPreparations T := by
  have sum {n : ℕ} (p : Fin n → ℝ) (v : Fin n → A.Space ⊗[ℝ] B.Space)
      (h : ∀ i, 0 ≤ p i ∧ ∃ w ∈ P.cone, T.table w = v i) :
      ∃ w ∈ P.cone, T.table w = ∑ i, p i • v i := by
    choose w hw he using fun i => (h i).2
    refine ⟨∑ i, p i • w i, ?_, by simp [map_sum, he]⟩
    suffices ∀ s : Finset (Fin n), ∑ i ∈ s, p i • w i ∈ P.cone from this _
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact P.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact P.plus (P.scale (hw i) _ (h i).1) ih
  intro x hx y hy
  obtain ⟨m, f, p, hf, rfl⟩ := ha x hx
  obtain ⟨n, g, q, hg, rfl⟩ := hb y hy
  rw [TensorProduct.sum_tmul]
  simp only [← TensorProduct.smul_tmul']
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  apply sum
  intro i
  refine ⟨(hf i).2, sum _ _ fun j => ⟨(hg j).2, ?_⟩⟩
  simpa [ht] using hloc _ (hf i).1 _ (hg j).1 z hz


/-- One accessible pair with prescribed marginals suffices. The right
marginal is pure. Conditioning, allowed local changes and the generation
of the two cones by mixtures are independent operational inputs. -/
theorem products_of_pure_marginal (T : LocalTomography A B P) {a : A.Space} {b : B.Space}
    (U : Set (A.Space →ₗ[ℝ] A.Space)) (W : Set (B.Space →ₗ[ℝ] B.Space))
    (ha : ∀ x ∈ A.cone, ∃ (n : ℕ) (f : Fin n → A.Space →ₗ[ℝ] A.Space) (p : Fin n → ℝ),
      (∀ i, f i ∈ U ∧ 0 ≤ p i) ∧ x = ∑ i, p i • f i a)
    (hb : ∀ y ∈ B.cone, ∃ (n : ℕ) (g : Fin n → B.Space →ₗ[ℝ] B.Space) (q : Fin n → ℝ),
      (∀ i, g i ∈ W ∧ 0 ≤ q i) ∧ y = ∑ i, q i • g i b)
    (hloc : ∀ f ∈ U, ∀ g ∈ W, ∀ z ∈ P.cone, ∃ w ∈ P.cone,
      T.table w = TensorProduct.map f g (T.table z))
    {z : P.Space} (hz : z ∈ P.cone)
    (u : Module.Dual ℝ A.Space) (v : Module.Dual ℝ B.Space)
    (tests : Set (Module.Dual ℝ A.Space)) (hs : Submodule.span ℝ tests = ⊤)
    (hnorm : v b = 1)
    (hpure : ∀ x ∈ B.cone, ∀ y ∈ B.cone, x + y = b → ∃ r : ℝ, x = r • b)
    (hcond : ∀ e ∈ tests, slice (T.table z) e ∈ B.cone ∧ slice (T.table z) (u - e) ∈ B.cone)
    (hleft : ∀ e ∈ tests, v (slice (T.table z) e) = e a) (hright : slice (T.table z) u = b) :
    ProductPreparations T :=
  products_of_orbits T U W ha hb hloc hz
    (pure_marginal_product u v tests hs hnorm hpure hcond hleft hright)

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

/-- A pair constrained to have its second bit always zero. The first
marginal recovers every preparation, yet the outcome 01 is absent. -/
def pinned : LocalTomography (Bit) (Bit) (Bit) where
  table := (TensorProduct.mk ℝ (Bit).Space (Bit).Space).flip (outcome 0)
  separates := by
    intro x _ y _ h
    apply (classicalEquiv 2).injective
    funext i
    have he := congrArg (fun t : (Bit).Space ⊗[ℝ] (Bit).Space =>
      readAt 0 (slice t (readAt i))) h
    change readAt 0 (slice (x ⊗ₜ[ℝ] outcome 0) (readAt i)) =
      readAt 0 (slice (y ⊗ₜ[ℝ] outcome 0) (readAt i)) at he
    simp only [slice_product, map_smul, read_outcome, if_true, smul_eq_mul, mul_one] at he
    exact he

theorem tomography_without_products : ¬ ProductPreparations pinned := by
  intro hp
  obtain ⟨z, _, hz⟩ := hp _ (outcome_mem 0) _ (outcome_mem 1)
  change z ⊗ₜ[ℝ] outcome 0 = outcome 0 ⊗ₜ[ℝ] outcome 1 at hz
  have he := congrArg (fun t : (Bit).Space ⊗[ℝ] (Bit).Space =>
    readAt 1 (slice t (readAt 0))) hz
  simp [slice_product, read_outcome] at he

end
end FromAxioms.Products
