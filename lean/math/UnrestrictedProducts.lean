import math.FiniteMixtures
import math.Conditioning

namespace Theory.FiniteMixtures
open StateCount Apart Products TestCones Set
open scoped TensorProduct
noncomputable section

variable {B : StateCount.System}

variable (v : Weight B)

variable {A P : StateCount.System} (T : LocalTomography A B P) (u : Weight A) (E : Tests A)

/-- The closedness of the joint cone and the compactness of the base
can both be dropped from the product proof. -/
theorem products_iff (hs : Separates E) (hc : Conditions T u E) (hb : ClosedCone B) :
    ProductPreparations T ↔ Compatible T u v E := by
  refine ⟨compatible_of_products T u v E,?_⟩
  intro h x hx y hy
  by_cases h0 : x = 0
  · exact ⟨0,P.zero,by simp [h0]⟩
  obtain ⟨a,ha,he⟩ := normalize u hx h0
  have hprod : a ⊗ₜ[ℝ] y ∈ T.table '' P.cone := by
    refine induction v hb (fun b => a ⊗ₜ[ℝ] b ∈ T.table '' P.cone) ?_ ?_ ?_ ?_ y hy
    · exact ⟨0,P.zero,by simp⟩
    · rintro b c ⟨w,hw,hw'⟩ ⟨z,hz,hz'⟩
      exact ⟨w+z,P.plus hw hz,by rw [map_add,hw',hz',TensorProduct.tmul_add]⟩
    · rintro r hr b ⟨z,hz,hz'⟩
      exact ⟨r • z,P.scale hz r hr,by rw [map_smul,hz',TensorProduct.tmul_smul]⟩
    · intro b he'
      obtain ⟨z,hz⟩ := h a ha b he'.1
      exact ⟨z,hz.1,product_of_extreme T u v E (span_tests E hs) hc he' hz⟩
  obtain ⟨z,hz,hz'⟩ := hprod
  exact ⟨u.total x • z,P.scale hz _ (u.pos _ hx h0).le,
    by rw [map_smul,hz',TensorProduct.smul_tmul',← he]⟩

theorem products_of_labs {I J : Type*} (D : TestsFor A) (R : TestsFor B)
    (hc : Complete R.tests) (ho : Odds T D.tests R.tests)
    (labs : SeparateLabs T D.weight R.weight D.tests I J) : ProductPreparations T :=
  (products_iff R.weight T D.weight D.tests D.separates (conditioning T D R hc ho)
    (closed_of_complete hc)).mpr (compatible_of_labs T _ _ _ labs)

/-- If every bounded test is available on the right, closedness of
that local cone suffices. No hypothesis is placed on joint limits. -/
theorem products_of_unrestricted {I J : Type*} (D : TestsFor A) (R : TestsFor B)
    (hu : R.Unrestricted) (hb : ClosedCone B) (ho : Odds T D.tests R.tests)
    (labs : SeparateLabs T D.weight R.weight D.tests I J) : ProductPreparations T :=
  products_of_labs T D R ((R.complete_iff_closed hu).mpr hb) ho labs
end
end Theory.FiniteMixtures
