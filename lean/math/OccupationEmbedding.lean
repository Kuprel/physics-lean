import math.BosonLevels
import math.FockSlices

/-!
# Extending square-summable occupation vectors by zero

The isometry is defined on the full Hilbert space. Its range consists
of exactly the vectors supported on the injected labels.
-/
namespace Theory.OccupationEmbedding
noncomputable section
set_option autoImplicit false
open DiagonalEnergy BosonLevels
variable {I J : Type*} (e : I ↪ J)

open scoped Classical in
def fill (x : Space I) (j : J) := if h : j ∈ Set.range e then x h.choose else 0

theorem hit (x : Space I) (i : I) : fill e x (e i) = x i := by
  have h : e i ∈ Set.range e := ⟨i,rfl⟩
  simp [fill,h]

theorem miss (x : Space I) {j : J} (h : j ∉ Set.range e) : fill e x j = 0 := by
  simp [fill,h]

theorem mass (x : Space I) : HasSum (fun j => ‖fill e x j‖^2) (‖x‖^2) := by
  rw [← e.injective.hasSum_iff (fun j h => by rw [miss e x h,norm_zero,zero_pow (by decide)])]
  simp only [Function.comp_def,hit]
  exact (FockSlices.mass x) ▸ ((FockSlices.square _).mp (lp.memℓp x)).hasSum

def embed : Space I →ₗᵢ[ℂ] Space J where
  toFun x := ⟨fill e x,(FockSlices.square _).mpr (mass e x).summable⟩
  map_add' x y := by
    apply lp.ext
    funext j
    change fill e (x+y) j = fill e x j + fill e y j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [hit,hit,hit]
      rfl
    rw [miss e _ h,miss e _ h,miss e _ h,zero_add]
  map_smul' c x := by
    apply lp.ext
    funext j
    change fill e (c • x) j = c * fill e x j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [hit,hit]
      rfl
    rw [miss e _ h,miss e _ h,mul_zero]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (FockSlices.mass _).symm.trans (mass e x).tsum_eq

theorem embed_apply (x : Space I) (j : J) : embed e x j = fill e x j := rfl

theorem range (y : Space J) : y ∈ Set.range (embed e) ↔ ∀ j, y j ≠ 0 → j ∈ Set.range e := by
  constructor
  · rintro ⟨x,rfl⟩ j h
    by_contra g
    exact h (miss e x g)
  · intro h
    refine ⟨⟨fun i => y (e i),(FockSlices.square _).mpr
      (((FockSlices.square _).mp (lp.memℓp y)).comp_injective e.injective)⟩,?_⟩
    apply lp.ext
    funext j
    rw [embed_apply]
    by_cases g : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := g
      rw [hit]
      rfl
    rw [miss e _ g,not_ne_iff.mp (mt (h j) g)]

theorem on_basis [DecidableEq I] [DecidableEq J] (i : I) :
    embed e (basis i) = basis (e i) := by
  apply lp.ext
  funext j
  rw [embed_apply]
  by_cases g : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := g
    simp [hit,basis,ket,lp.single_apply,Pi.single_apply,e.injective.eq_iff]
  have ne : j ≠ e i := fun a => g ⟨i,a.symm⟩
  simp [miss e _ g,basis,ket,lp.single_apply,ne]

end
end Theory.OccupationEmbedding
