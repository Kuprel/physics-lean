import math.PairCalibration
import math.CalibratedPair
import physics.PairReadout
import physics.BinarySubspaces

namespace Theory.CalibratedPair
noncomputable section
open Set StateCount Laboratory Reconstruction CompleteReadouts
open PairTables WeightedReachability Axioms
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) (X : Complete (observed D 2) 2) (J : Joint X X (observed D 4))

local notation "P" => StateCount.System.Space (F 4)
local notation "B" => StateCount.System.Space (F 2)

/-- On product preparations the recorded outcomes are independent
and the tomography map gives the product table. -/
def Products : Prop :=
  ∀ x ∈ (observed D 2).states, ∀ y ∈ (observed D 2).states,
    ∃ z : (observed D 4).states, (Laboratory.pair L).table z.val = x ⊗ₜ[ℝ] y ∧
      ∀ i j, J.E.both z i j = X.p i x * X.p j y

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (cal : UnitOnBase (L.tests 2).weight C)

local notation "one" => AffineMap.const ℝ V (1:ℝ)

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

include cal in
/-- Construct the agreement face with its actual test, weight and
extension property, using the same embedding for all three. -/
theorem pair_face (rem : TestExtension.Subspaces (observed D)) (prod : Products D X J) :
    ∃ M : PairFaceIsBit C (Laboratory.pair L), A19 (observed D 2) (observed D 4) M.face.embed ∧
      A20 (observed D 2) (observed D 4) M.face.embed ∧ homog C M.test = X.p 0 := by
  obtain ⟨e,he⟩ := rule D X C
  let a := (C.coords (X.x 0)).2
  have ha := coords_mem D C cal (X.state 0)
  have yes : e a = 1 := by
    rw [← homog_unit C e (unit D C cal (X.state 0)),he]
    simp [X.exact_on]
  have no : ∃ b ∈ S, e b = 0 := by
    refine ⟨_,coords_mem D C cal (X.state 1),?_⟩
    rw [← homog_unit C e (unit D C cal (X.state 1)),he]
    simp [X.exact_on]
  have valid (v) (hv : v ∈ S) : 0 ≤ e v ∧ e v ≤ 1 := by
    obtain ⟨x,hx,eq⟩ := BinarySubspaces.preparation D C cal hv
    rw [← homog_unit C e eq,he]
    exact (observed D 2).valid _ (X.test 0) hx
  have single := BinarySubspaces.single_level_face D C rem cal e (by rw [he]; exact X.test 0) no
  have pure := pure_of_unique e valid ha yes single
  obtain ⟨Q,j,h15,h16,h17,read⟩ := PairReadout.disagreement (observed D) rem X X J
  have bit : (observed D 2).states = Apart.base (weight C) := by
    have w : (weight C).total = (L.tests 2).weight.total :=
      LinearMap.ext_on (base_spans (L.tests 2).weight) fun x hx => (cal x hx).trans hx.2.symm
    change Apart.base (L.tests 2).weight = _
    rw [Apart.base,Apart.base,w]
  have pair : (observed D 4).states = Apart.base (L.tests 4).weight := rfl
  let face : ProperFace (F 2) (F 4) := {
    embed := j
    faithful := WeightedOmission.faithful bit pair h15
    effect := Q.p 0 + Q.p 1
    nonneg := fun y hy => add_nonneg (WeightedOmission.nonnegative pair (Q.test 0) y hy)
      (WeightedOmission.nonnegative pair (Q.test 1) y hy)
    face := WeightedOmission.zero_face bit pair h15
    possible := ⟨Q.x 0,(Q.state 0).1,by simp [Q.exact_on]⟩ }
  have wt (x : B) : PairTables.total C (Laboratory.pair L) (j x) = (C.coords x).1 := by
    rw [← total D X J C cal prod]
    exact LinearMap.congr_fun (WeightedOmission.preserves bit pair h15) x
  exact ⟨⟨face,e,valid,a,pure,yes,no,wt,mismatch D X J C cal prod e he _ read⟩,h16,h17,he⟩
end
end Theory.CalibratedPair
