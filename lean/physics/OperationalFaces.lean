import math.OperationalFaces
import physics.PureReachability
import physics.WeightedTables

namespace Theory.OperationalFaces
noncomputable section
open Set Axioms ModelOperations

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {L : Operations V} {R : Operations W} {p : Module.Dual ℝ W}
    {j : V →ₗ[ℝ] W} (h : OmissionFace L R p j)

include h in
theorem bijective : BijOn j L.states (face R p) := by
  rw [face,← h.2]
  exact h.1.bijOn_image

def chart (h : OmissionFace L R p j) : L.states ≃ face R p := (bijective h).equiv _

theorem chart_apply (x : L.states) : (chart h x).val = j x := rfl

theorem back (x : face R p) : j ((chart h).symm x) = x.val :=
  congrArg Subtype.val ((chart h).apply_symm_apply x)

theorem affine_inverse (mix : A1 L) (x y z : face R p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) (hz : z.val = a • x.val + b • y.val) :
    ((chart h).symm z).val =
      a • ((chart h).symm x).val + b • ((chart h).symm y).val := by
  apply h.1 ((chart h).symm z).property
    (mix ((chart h).symm x).property ((chart h).symm y).property ha hb sum)
  rw [map_add,map_smul,map_smul,back,back,back,hz]

theorem tests (testRestriction : A17 L R j) (e : Module.Dual ℝ W) (he : e ∈ R.effects) :
    ∃ f ∈ L.effects, ∀ y : face R p, e y = f ((chart h).symm y) := by
  obtain ⟨f,hf,hg⟩ := testRestriction e he
  refine ⟨f,hf,fun y => ?_⟩
  rw [← hg _ ((chart h).symm y).property,back]

include h in
/-- Equality of the induced sets of transformations, so different
devices realizing the same change are identified on preparations. -/
theorem controls (extendChanges : A18 L R j) (restrictChanges : A19 L R j) (F : L.states → W) :
    (∃ g ∈ L.changes, ∀ x : L.states, F x = j (g x)) ↔
    (∃ f ∈ R.changes, ⇑f '' face R p = face R p ∧ ∀ x : L.states, F x = f (j x)) := by
  rw [face,← h.2]
  constructor
  · rintro ⟨g,hg,e⟩
    obtain ⟨f,hf,eq⟩ := extendChanges g hg
    exact ⟨f,hf,stabilizes hg eq,fun x => (e x).trans (eq _ x.property).symm⟩
  · rintro ⟨f,hf,hfix,e⟩
    obtain ⟨g,hg,eq⟩ := restrictChanges f hf hfix
    exact ⟨g,hg,fun x => (e x).trans (eq _ x.property)⟩

section Mismatch
open WeightedTables
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)

/-- A3 realizes the disagreement event. The two complementary off-diagonal
cells are exactly the probabilities that have to vanish. -/
theorem disagreement (O : Operations (Joint T U)) (same : O.states = range (data E))
    (e : T) (f : U) (a3 : A3 O (record e f)) :
    ∃ q ∈ O.effects, ∀ x ∈ cone (range (data E)), q x = mismatch e f x := by
  let b := fun i : Outcome => if i.1 = i.2 then (0:ℝ) else 1
  obtain ⟨q,hq,H⟩ := grouped E O same e f a3 b (by intro i; unfold b; split <;> simp)
  refine ⟨q,hq,fun x hx => ?_⟩
  rw [H x hx,Fintype.sum_prod_type]
  simp [b,bilinear,mismatch]

/-- Exactly which OmissionFace instance is needed to identify the shared face. -/
theorem calibrated (O : Operations (Joint T U)) (same : O.states = range (data E))
    (e : T) (f : U) {q : Module.Dual ℝ (Joint T U)} {i : V →ₗ[ℝ] Joint T U}
    (reads : ∀ x ∈ cone (range (data E)), q x = mismatch e f x) (faceEmbedding : OmissionFace L O q i) :
    BijOn i L.states {x ∈ O.states | x (some e) none = x (some e) (some f) ∧
      x none (some f) = x (some e) (some f)} := by
  have eq : face O q = {x ∈ O.states | x (some e) none = x (some e) (some f) ∧
      x none (some f) = x (some e) (some f)} := by
    ext x
    refine and_congr_right fun hx => ?_
    have mem := ((units E x).mpr (same.subset hx)).1
    rw [reads _ mem,shared E mem]
  rw [← eq]
  exact bijective faceEmbedding
end Mismatch
end
end Theory.OperationalFaces
