import FromAxioms.PureReachability
import FromAxioms.WeightedTables

/-!
# Calibration of a selected face

The omitted outcome and the embedding must refer to the same experiment.
A15 identifies the state set, A16 handles the tests, and A17 and A18
identify the actions seen on that set. The mismatch calculation below
identifies which outcome has to be omitted for the shared bit face.
-/
namespace FromAxioms.OperationalFaces
noncomputable section
open Set SourceNode ModelOperations

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {L : Operations V} {R : Operations W} {p : Module.Dual ℝ W}
    {j : V →ₗ[ℝ] W} (h : A15 L R p j)

def face (R : Operations W) (p : Module.Dual ℝ W) := {y ∈ R.states | p y = 0}

include h in
theorem bijective : BijOn j L.states (face R p) := by
  rw [face,← h.2]
  exact h.1.bijOn_image

def chart (h : A15 L R p j) : L.states ≃ face R p := (bijective h).equiv _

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

theorem tests (a16 : A16 L R j) (e : Module.Dual ℝ W) (he : e ∈ R.effects) :
    ∃ f ∈ L.effects, ∀ y : face R p, e y = f ((chart h).symm y) := by
  obtain ⟨f,hf,hg⟩ := a16 e he
  refine ⟨f,hf,fun y => ?_⟩
  rw [← hg _ ((chart h).symm y).property,back]

theorem stabilizes {f : Module.End ℝ W} {g : Module.End ℝ V} (hg : g ∈ L.changes)
    (eq : ∀ x ∈ L.states, f (j x) = j (g x)) :
    ⇑f '' (⇑j '' L.states) = ⇑j '' L.states := by
  rw [← image_comp, image_congr (show EqOn (⇑f ∘ ⇑j) (⇑j ∘ ⇑g) L.states from eq),
    image_comp,L.onto _ hg]

include h in
/-- Equality of the induced sets of transformations, so different
devices realizing the same change are identified on preparations. -/
theorem controls (a17 : A17 L R j) (a18 : A18 L R j) (F : L.states → W) :
    (∃ g ∈ L.changes, ∀ x : L.states, F x = j (g x)) ↔
    (∃ f ∈ R.changes, ⇑f '' face R p = face R p ∧ ∀ x : L.states, F x = f (j x)) := by
  rw [face,← h.2]
  constructor
  · rintro ⟨g,hg,e⟩
    obtain ⟨f,hf,eq⟩ := a17 g hg
    exact ⟨f,hf,stabilizes hg eq,fun x => (e x).trans (eq _ x.property).symm⟩
  · rintro ⟨f,hf,hfix,e⟩
    obtain ⟨g,hg,eq⟩ := a18 f hf hfix
    exact ⟨g,hg,fun x => (e x).trans (eq _ x.property)⟩

section Mismatch
open WeightedTables
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)

def mismatch (e : T) (f : U) : Module.Dual ℝ (Joint T U) :=
  cell e f (true,false) + cell e f (false,true)

theorem shared {x : Joint T U} (hx : x ∈ cone (range (data E))) (e : T) (f : U) :
    mismatch e f x = 0 ↔ x (some e) none = x (some e) (some f) ∧
      x none (some f) = x (some e) (some f) := by
  change cell e f (true,false) x + cell e f (false,true) x = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (nonnegative E hx e f _) (nonnegative E hx e f _)]
  exact and_congr sub_eq_zero sub_eq_zero

/-- A6 realizes the disagreement event. The two complementary off-diagonal
cells are exactly the probabilities that have to vanish. -/
theorem disagreement (O : Operations (Joint T U)) (same : O.states = range (data E))
    (e : T) (f : U) (a6 : A6 O (record e f)) :
    ∃ q ∈ O.effects, ∀ x ∈ cone (range (data E)), q x = mismatch e f x := by
  let b := fun i : Outcome => if i.1 = i.2 then (0:ℝ) else 1
  obtain ⟨q,hq,H⟩ := grouped E O same e f a6 b (by intro i; unfold b; split <;> simp)
  refine ⟨q,hq,fun x hx => ?_⟩
  rw [H x hx,Fintype.sum_prod_type]
  simp [b,bilinear,mismatch]

/-- Exactly which A15 instance is needed to identify the shared face. -/
theorem calibrated (O : Operations (Joint T U)) (same : O.states = range (data E))
    (e : T) (f : U) {q : Module.Dual ℝ (Joint T U)} {i : V →ₗ[ℝ] Joint T U}
    (reads : ∀ x ∈ cone (range (data E)), q x = mismatch e f x) (a15 : A15 L O q i) :
    BijOn i L.states {x ∈ O.states | x (some e) none = x (some e) (some f) ∧
      x none (some f) = x (some e) (some f)} := by
  have eq : face O q = {x ∈ O.states | x (some e) none = x (some e) (some f) ∧
      x none (some f) = x (some e) (some f)} := by
    ext x
    refine and_congr_right fun hx => ?_
    have mem := ((units E x).mpr (same.subset hx)).1
    rw [reads _ mem,shared E mem]
  rw [← eq]
  exact bijective a15

end Mismatch

end
end FromAxioms.OperationalFaces
