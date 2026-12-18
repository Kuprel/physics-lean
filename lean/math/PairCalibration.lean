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

variable (J : Coupling X X (observed D 4))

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

/-- On product preparations the recorded outcomes are independent
and the tomography map gives the product table. -/
def Products : Prop :=
  ∀ x ∈ (observed D 2).states, ∀ y ∈ (observed D 2).states,
    ∃ z : (observed D 4).states, (Laboratory.pair L).table z.val = x ⊗ₜ[ℝ] y ∧
      ∀ i j, J.E.both z i j = X.p i x * X.p j y

include cal in
theorem total (prod : Products D X J) :
    (L.tests 4).total = PairTables.total C (Laboratory.pair L) := by
  apply product_ext D
  intro x hx y hy
  obtain ⟨z,hz,_⟩ := prod x hx y hy
  refine ⟨z.val,hz,?_⟩
  have eq := pairOdds_product C (Laboratory.pair L)
    (unit D C cal hx) (unit D C cal hy) hz one one
  exact (show (L.tests 4).total z.val = 1 from z.property.2).trans
    ((mul_one (1:ℝ)).symm.trans eq.symm)

include cal in
theorem mismatch (prod : Products D X J) (e : V →ᵃ[ℝ] ℝ) (he : homog C e = X.p 0)
    (p : Module.Dual ℝ P)
    (read : ∀ z : (observed D 4).states, p z.val = J.E.both z 0 1 + J.E.both z 1 0) :
    ∀ z : P, p z = pairOdds C (Laboratory.pair L) z e (one - e) +
      pairOdds C (Laboratory.pair L) z (one - e) e := by
  suffices eq : p = joint_rule (L := L) C e (one - e) + joint_rule (L := L) C (one - e) e from
    fun z => LinearMap.congr_fun eq z
  apply product_ext D
  intro x hx y hy
  obtain ⟨z,hz,pair⟩ := prod x hx y hy
  refine ⟨z.val,hz,?_⟩
  have yes (a) (ha : a ∈ (observed D 2).states) : X.p 0 a = e (C.coords a).2 := by
    rw [← he,homog_unit C e (unit D C cal ha)]
  have no (a) (ha : a ∈ (observed D 2).states) :
      X.p 1 a = (one - e) (C.coords a).2 := by
    have h := X.total a ha
    rw [Fin.sum_univ_two,yes _ ha] at h
    change _ = 1 - e (C.coords a).2
    linarith
  change p z.val = pairOdds C (Laboratory.pair L) z.val e (one - e) +
    pairOdds C (Laboratory.pair L) z.val (one - e) e
  rw [read,pair,pair,pairOdds_product C _ (unit D C cal hx) (unit D C cal hy) hz,
    pairOdds_product C _ (unit D C cal hx) (unit D C cal hy) hz,yes x hx,no y hy,no x hx,yes y hy]

end
end Theory.CalibratedPair
