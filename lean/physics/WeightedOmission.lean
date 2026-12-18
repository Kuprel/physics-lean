import math.WeightedOmission
import physics.WeightedReachability
import physics.OperationalFaces

namespace Theory.WeightedOmission
noncomputable section
open Set StateCount Apart ModelOperations Axioms WeightedReachability

variable {A B : StateCount.System} {u : Weight A} {v : Weight B}
  {L : Operations A.Space} {R : Operations B.Space}
  {p : Module.Dual ℝ B.Space} {j : A.Space →ₗ[ℝ] B.Space}
  (small : L.states = base u) (large : R.states = base v)
  (a14 : OmissionFace L R p j)

include small large a14

theorem on_base :
    InjOn j (base u) ∧ ⇑j '' base u = {y ∈ base v | p y = 0} := by
  rw [← small,← large]
  exact a14

theorem preserves : v.total.comp j = u.total := by
  apply LinearMap.ext_on (base_spans u)
  intro x hx
  exact ((on_base small large a14).2.subset (mem_image_of_mem _ hx)).1.2.trans hx.2.symm

theorem faithful : InjOn j A.cone := by
  intro x hx y hy eq
  have hw : u.total x = u.total y := by
    rw [← preserves small large a14,LinearMap.comp_apply,LinearMap.comp_apply,eq]
  by_cases zx : x = 0
  · rw [zx,map_zero] at hw
    exact zx.trans (by by_contra h; exact (u.pos y hy (Ne.symm h)).ne hw)
  have pos := u.pos x hx zx
  have zy : y ≠ 0 := by
    intro h
    rw [h,map_zero] at hw
    exact pos.ne' hw
  obtain ⟨a,ha,ex⟩ := normalize u hx zx
  obtain ⟨b,hb,ey⟩ := normalize u hy zy
  rw [← hw] at ey
  rw [ex,ey,map_smul,map_smul] at eq
  have ab := (on_base small large a14).1 ha hb (smul_right_injective _ pos.ne' eq)
  exact ex.trans (by rw [ab]; exact ey.symm)

theorem zero_face :
    ⇑j '' A.cone = {y ∈ B.cone | p y = 0} := by
  have baseEq := (on_base small large a14).2
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases h : x = 0
    · rw [h,map_zero]
      exact ⟨B.zero,map_zero _⟩
    obtain ⟨a,ha,eq⟩ := normalize u hx h
    obtain ⟨hb,hp⟩ := baseEq.subset (mem_image_of_mem _ ha)
    rw [eq,map_smul]
    exact ⟨B.scale hb.1 _ (u.pos _ hx h).le,by rw [map_smul,hp,smul_zero]⟩
  · rintro ⟨hy,he⟩
    by_cases h : y = 0
    · exact ⟨0,A.zero,(map_zero _).trans h.symm⟩
    have pos := v.pos y hy h
    obtain ⟨b,hb,eq⟩ := normalize v hy h
    rw [eq,map_smul,smul_eq_mul] at he
    obtain ⟨a,ha,e⟩ := baseEq.symm.subset ⟨hb,(mul_eq_zero.mp he).resolve_left pos.ne'⟩
    exact ⟨v.total y • a,A.scale ha.1 _ pos.le,by rw [map_smul,e]; exact eq.symm⟩

def proper (test : p ∈ R.effects) (observed : ∃ y ∈ B.cone, 0 < p y) : ProperFace A B where
  embed := j
  faithful := faithful small large a14
  effect := p
  nonneg := nonnegative large test
  face := zero_face small large a14
  possible := observed

theorem dimension :
    Module.finrank ℝ ↥(Submodule.span ℝ {y ∈ B.cone | p y = 0}) = A.count := by
  have span : Submodule.span ℝ A.cone = ⊤ :=
    top_unique ((base_spans u).symm.le.trans (Submodule.span_mono (fun _ hx => hx.1)))
  rw [← zero_face small large a14,Submodule.span_image,span,Submodule.map_top]
  exact LinearMap.finrank_range_of_inj (System.injective j (faithful small large a14))

omit small large a14

/-- A zero test on the identity inclusion satisfies all the omission
clauses. Those clauses alone cannot force a strict dimension increase. -/
theorem trivial_omission (O : Operations A.Space) :
    OmissionFace O O 0 LinearMap.id ∧ A19 O O LinearMap.id ∧
    A20 O O LinearMap.id ∧ A21 O O LinearMap.id ∧ ¬ Nonempty (ProperFace A A) := by
  refine ⟨⟨fun _ _ _ _ h => h,by ext; simp⟩,fun f hf => ⟨f,hf,fun _ _ => rfl⟩,
    fun f hf => ⟨f,hf,fun _ _ => rfl⟩,fun f hf _ => ⟨f,hf,fun _ _ => rfl⟩,?_⟩
  rintro ⟨F⟩
  exact lt_irrefl _ F.count_lt

section Pair
open PairTables
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : Set X} (C : WeightedChart A S) (T : LocalTables A A B)
  (e : X →ᵃ[ℝ] ℝ) (a : X)

local notation "sure" => (AffineMap.const ℝ X (1:ℝ))

/-- The structure requested by the pair reconstruction uses OmissionFace
for the particular disagreement outcome in these coordinates. -/
def pair_face (bit : L.states = base (weight C)) (pair : R.states = base v)
    (cal : v.total = total C T)
    (test : p ∈ R.effects) (selected : OmissionFace L R p j)
    (valid : ∀ x ∈ S, 0 ≤ e x ∧ e x ≤ 1)
    (pure : a ∈ S.extremePoints ℝ) (yes : e a = 1) (no : ∃ b ∈ S, e b = 0)
    (reads : ∀ z, p z = pairOdds C T z e (sure - e) + pairOdds C T z (sure - e) e) :
    PairFaceIsBit C T where
  face := proper bit pair selected test (possible C T e a pure.1 yes no reads)
  test := e
  valid := valid
  poleState := a
  pure := pure
  yes := yes
  no := no
  weight x := by
    rw [← cal]
    exact LinearMap.congr_fun (preserves bit pair selected) x
  mismatch := reads
end Pair
end
end Theory.WeightedOmission
