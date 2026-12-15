import FromAxioms.FiniteMixtures

/-!
# Keeping the trials with a specified answer

An experiment can be conditioned on an actual recorded outcome of
positive weight. Only its observable probabilities are specified.
Separation then identifies the weighted vector, even at weight zero.
No assumption about unprepared vectors passing every test is used.
-/
namespace FromAxioms.Postselection
open StateCount Apart Products TestCones Set
open scoped TensorProduct
noncomputable section

variable {A B P : StateCount.System} (T : LocalTomography A B P)
    (D : TestsFor A) (R : TestsFor B)

/-- For each recorded event of positive weight, the frequencies after
selection agree with a preparation of Bob's system, for every Bob test. -/
def Retain : Prop :=
  ∀ z ∈ P.cone, ∀ e ∈ D.tests, let y := slice (T.table z) e
    0 < R.total y → ∃ b ∈ base R.weight, ∀ f ∈ R.tests, f y / R.total y = f b

theorem recognized {x y : B.Space} (h : ∀ f ∈ R.tests, f x = f y) : x = y := by
  obtain ⟨a,ha,b,hb,he⟩ := B.difference (x-y)
  apply sub_eq_zero.mp
  rw [he,sub_eq_zero]
  apply R.separates a ha b hb
  intro f hf
  apply sub_eq_zero.mp
  rw [← map_sub,← he,map_sub,h f hf,sub_self]

theorem slice_mem (h : Retain T D R) (ho : Odds T D.tests R.tests)
    (z) (hz : z ∈ P.cone) (e) (he : e ∈ D.tests) : slice (T.table z) e ∈ B.cone := by
  let y := slice (T.table z) e
  by_cases ht : 0 < R.total y
  · obtain ⟨b,hb,hf⟩ := h z hz e he ht
    have hy : y = R.total y • b := by
      apply recognized R
      intro f hfe
      rw [map_smul,smul_eq_mul,mul_comm]
      exact (div_eq_iff ht.ne').mp (hf f hfe)
    change y ∈ _
    rw [hy]
    exact B.scale hb.1 _ ht.le
  · have hy : y = 0 := by
      apply recognized R
      intro f hf
      have hg : 0 ≤ R.total y - f y := ho z hz e he _ (R.complement f hf)
      rw [map_zero]
      exact (le_trans (sub_nonneg.mp hg) (le_of_not_gt ht)).antisymm (ho z hz e he f hf)
    change y ∈ _
    rw [hy]
    exact B.zero

theorem conditions (h : Retain T D R) (ho : Odds T D.tests R.tests) :
    Conditions T D.weight D.tests := fun z hz e he =>
  ⟨slice_mem T D R h ho z hz e he,slice_mem T D R h ho z hz _ (D.complement _ he)⟩

theorem retain_iff (ho : Odds T D.tests R.tests) :
    Retain T D R ↔ Conditions T D.weight D.tests := by
  refine ⟨fun h => conditions T D R h ho,?_⟩
  intro hc z hz e he
  dsimp only
  intro ht
  have hp := (hc z hz e he).1
  refine ⟨(R.total (slice (T.table z) e))⁻¹ • slice (T.table z) e,
    ⟨B.scale hp _ (inv_nonneg.mpr ht.le),?_⟩,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ ht.ne'
  · intro f _
    rw [map_smul,smul_eq_mul,div_eq_inv_mul]

theorem products_of_closed {I J : Type*} (h : Retain T D R) (ho : Odds T D.tests R.tests)
    (hc : ClosedCone B) (d : SeparateLabs T D.weight R.weight D.tests I J) :
    ProductPreparations T :=
  (FiniteMixtures.products_iff R.weight T D.weight D.tests D.separates
    (conditions T D R h ho) hc).mpr (compatible_of_labs T _ _ _ d)

end
end FromAxioms.Postselection
