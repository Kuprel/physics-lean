import math.Products

/-!
# Which joint preparations does separate control guarantee?

Each lab can obtain any of its local states, and its readings are unaffected
by the other setting. This only prescribes marginals. Conditioning forces
factorization when the right marginal is extreme. Convexity and closure
then give existence of a product for every mixed state too.

These are operational inputs beyond local tomography. The locked example
has both local ranges and valid conditioning, yet lacks separate control.
-/

namespace Theory.Apart
open StateCount Set Products
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System}

/-- A total-weight functional is positive on every nonzero preparation. -/
structure Weight (A : StateCount.System) where
  total : Module.Dual ℝ A.Space
  pos : ∀ x ∈ A.cone, x ≠ 0 → 0 < total x

def base (u : Weight A) : Set A.Space := {x ∈ A.cone | u.total x = 1}

theorem base_convex (u : Weight A) : Convex ℝ (base u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨A.plus (A.scale hx.1 a ha) (A.scale hy.1 b hb), ?_⟩
  rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, hab]

theorem normalize (u : Weight A) {x : A.Space} (hx : x ∈ A.cone) (hne : x ≠ 0) :
    ∃ a ∈ base u, x = u.total x • a := by
  have ht := u.pos x hx hne
  refine ⟨(u.total x)⁻¹ • x, ⟨A.scale hx _ (inv_nonneg.mpr ht.le), ?_⟩, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

theorem extreme_ray (v : Weight B) {b : B.Space} (hb : b ∈ (base v).extremePoints ℝ)
    (x : B.Space) (hx : x ∈ B.cone) (y : B.Space) (hy : y ∈ B.cone) (he : x + y = b) :
    ∃ r : ℝ, x = r • b := by
  by_cases h : x = 0
  · exact ⟨0,by rw [zero_smul,h]⟩
  by_cases k : y = 0
  · exact ⟨1,by simpa [k] using he⟩
  obtain ⟨a,ha,he₁⟩ := normalize v hx h
  obtain ⟨c,hc,he₂⟩ := normalize v hy k
  have ht : v.total x + v.total y = 1 := by rw [← map_add, he, hb.1.2]
  have hs : b ∈ openSegment ℝ a c :=
    ⟨_,_,v.pos x hx h,v.pos y hy k,ht,by rwa [← he₁, ← he₂]⟩
  exact ⟨v.total x, (mem_extremePoints.mp hb).2 a ha c hc hs |>.1 ▸ he₁⟩

variable (u : Weight A) (v : Weight B)
  (E : Set (Module.Dual ℝ A.Space))

/-- Distinguish weighted preparations using a system's own tests. -/
def Separates (E : Set (Module.Dual ℝ A.Space)) : Prop :=
  ∀ x ∈ A.cone, ∀ y ∈ A.cone, (∀ e ∈ E, e x = e y) → x = y

theorem span_tests (hs : Separates E) : Submodule.span ℝ E = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ A.Space).surjective φ
  obtain ⟨a,ha,b,hb,rfl⟩ := A.difference x
  have he : a = b := by
    apply hs a ha b hb
    intro e h
    have hz : e (a - b) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hφ e (Submodule.subset_span h)
    exact sub_eq_zero.mp ((map_sub e a b).symm.trans hz)
  rw [he, sub_self, map_zero]

variable {I J : Type*}

/-- Choose finite coordinates to express closedness and compactness on
the algebraic spaces in StateCount. -/
def coords (W : Type*) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :=
  (Module.finBasis ℝ W).equivFun

def CompactBase (v : Weight B) := IsCompact (coords B.Space '' base v)

def ClosedCone (P : StateCount.System) := IsClosed (coords P.Space '' P.cone)

/-! ## A pair allowing all local states individually need not allow their joint choice. -/

local notation "Bit" => classicalSystem 2

def mass (n : ℕ) : Weight (classicalSystem n) where
  total := ∑ i, (LinearMap.proj i) ∘ₗ (classicalEquiv n).toLinearMap
  pos x hx h := by
    have hm : ∃ i, 0 < classicalEquiv n x i := by
      by_contra! he
      apply h
      apply (classicalEquiv n).injective
      funext i
      rw [map_zero]
      exact le_antisymm (he i) (hx i)
    simpa [LinearMap.sum_apply] using Finset.sum_pos'
      (s := Finset.univ) (f := classicalEquiv n x) (fun j _ => hx j)
      (hm.imp fun _ h => ⟨Finset.mem_univ _,h⟩)

theorem mass_apply {n} (x : (classicalSystem n).Space) :
    (mass n).total x = ∑ i, classicalEquiv n x i := by simp [mass,LinearMap.sum_apply]

def read {n : ℕ} (i : Fin n) : Module.Dual ℝ (classicalSystem n).Space :=
  LinearMap.proj i ∘ₗ (classicalEquiv n).toLinearMap

theorem classical_separates (n : ℕ) : Separates (range (@read n)) := by
  intro x _ y _ he
  exact (classicalEquiv n).injective (funext fun i => he _ ⟨i,rfl⟩)

theorem classical_closed (n : ℕ) : ClosedCone (classicalSystem n) := by
  let f := (classicalEquiv n).symm.trans (coords (classicalSystem n).Space)
  have he : coords (classicalSystem n).Space '' (classicalSystem n).cone =
      f '' Set.Ici (0 : Fin n → ℝ) := by
    change _ = (coords (classicalSystem n).Space ∘ (classicalEquiv n).symm) '' _
    rw [image_comp, LinearEquiv.image_eq_preimage_symm (classicalEquiv n).symm,
      LinearEquiv.symm_symm]
    rfl
  unfold ClosedCone
  rw [he]
  exact f.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ isClosed_Ici

theorem classical_compact (n : ℕ) : CompactBase (mass n) := by
  let f := (classicalEquiv n).symm.trans (coords (classicalSystem n).Space)
  let S := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have he : coords (classicalSystem n).Space '' base (mass n) = f '' S := by
    change _ = (coords (classicalSystem n).Space ∘ (classicalEquiv n).symm) '' _
    rw [image_comp, LinearEquiv.image_eq_preimage_symm (classicalEquiv n).symm,
      LinearEquiv.symm_symm]
    congr 1
    ext x
    simp [S, base, classical_mem_cone, mass_apply]
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
    · intro x hx
      refine ⟨hx.1,fun i => ?_⟩
      exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
        (Finset.mem_univ i)).trans_eq hx.2
  unfold CompactBase
  rw [he]
  exact hc.image f.toLinearMap.continuous_of_finiteDimensional

theorem classical_nonempty (n : ℕ) (hn : 1 ≤ n) : (base (mass n)).Nonempty := by
  refine ⟨(classicalEquiv n).symm (Pi.single ⟨0,hn⟩ 1),?_,?_⟩
  · rw [classical_mem_cone, LinearEquiv.apply_symm_apply]
    intro i
    simp [Pi.single_apply]; split <;> norm_num
  · simp [mass_apply]
end
end Theory.Apart
