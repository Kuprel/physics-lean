import math.CalibratedPair
import math.ObservedTests
import math.CompleteReadouts

namespace Theory.CalibratedPair
noncomputable section
open Set StateCount Laboratory Reconstruction CompleteReadouts
open PairTables WeightedReachability
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) (X : Complete (observed D 2) 2)

local notation "P" => StateCount.System.Space (F 4)
local notation "B" => StateCount.System.Space (F 2)

/-- Only products of normalized preparations are required. -/
theorem product_ext (f g : Module.Dual ℝ P)
    (h : ∀ x ∈ (observed D 2).states, ∀ y ∈ (observed D 2).states,
      ∃ z : P, (Laboratory.pair L).table z = x ⊗ₜ[ℝ] y ∧ f z = g z) :
    f = g := by
  let M := Laboratory.pair L
  let H := LinearEquiv.ofBijective M.table
    ⟨StateCount.System.injective _ M.separates,M.onto⟩
  have eq : f ∘ₗ H.symm.toLinearMap = g ∘ₗ H.symm.toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext_on (base_spans (L.tests 2).weight)
    intro x hx
    apply LinearMap.ext_on (base_spans (L.tests 2).weight)
    intro y hy
    obtain ⟨z,hz,read⟩ := h x hx y hy
    change f (H.symm (x ⊗ₜ[ℝ] y)) = g (H.symm (x ⊗ₜ[ℝ] y))
    change H z = _ at hz
    rw [← hz,H.symm_apply_apply,read]
  apply LinearMap.ext
  intro z
  obtain ⟨t,rfl⟩ := H.symm.surjective z
  exact LinearMap.congr_fun eq t

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (cal : UnitOnBase (L.tests 2).weight C)

local notation "one" => AffineMap.const ℝ V (1:ℝ)

theorem unit (cal : UnitOnBase (L.tests 2).weight C) {x : B} (hx : x ∈ (observed D 2).states) :
    C.coords x = (1,(C.coords x).2) := Prod.ext (cal x hx) rfl

theorem rule : ∃ e : V →ᵃ[ℝ] ℝ, homog C e = X.p 0 := by
  have onto : Function.Surjective (homog C) :=
    (LinearMap.dualMap_surjective_of_injective
      (StateCount.System.injective C.coords C.faithful)).comp weightedRule.surjective
  exact onto _

def joint_rule (e f : V →ᵃ[ℝ] ℝ) : Module.Dual ℝ P :=
  TensorProduct.dualDistrib ℝ B B (homog C e ⊗ₜ[ℝ] homog C f) ∘ₗ (Laboratory.pair L).table

include cal in
theorem coords_mem {x : B} (hx : x ∈ (observed D 2).states) : (C.coords x).2 ∈ S := by
  obtain ⟨r,_,u,hu,eq⟩ := C.image.subset ⟨x,hx.1,rfl⟩
  have h : r = 1 := by
    have e := cal x hx
    rw [eq] at e
    exact (mul_one _).symm.trans e
  rw [h,one_smul] at eq
  rw [eq]
  exact hu

end
end Theory.CalibratedPair
