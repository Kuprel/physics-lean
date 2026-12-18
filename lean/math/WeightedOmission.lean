import math.WeightedReachability
import math.OperationalFaces

/-!
# From the normalized omission experiment to a weighted face

The omission condition fixes the zero set on normalized states. Normalization then
determines the embedding on the entire cone and even its span. The
omitted outcome must be observable somewhere for the face to be
proper. For disagreement of a pair this follows from the two opposite
single-bit preparations.
-/
namespace Theory.WeightedOmission
noncomputable section
open Set StateCount Apart ModelOperations WeightedReachability

variable {A B : StateCount.System} {u : Weight A} {v : Weight B}
  {L : Operations A.Space} {R : Operations B.Space}
  {p : Module.Dual ℝ B.Space} {j : A.Space →ₗ[ℝ] B.Space}

theorem nonnegative (large : R.states = base v) (test : p ∈ R.effects) (y : B.Space) (hy : y ∈ B.cone) :
    0 ≤ p y := by
  by_cases h : y = 0
  · rw [h,map_zero]
  obtain ⟨b,hb,eq⟩ := normalize v hy h
  rw [eq,map_smul,smul_eq_mul]
  exact mul_nonneg (v.pos _ hy h).le (R.valid _ test (large.symm.subset hb)).1

/- Recover weighted embeddings from their restrictions to the unit slice. -/
section Slices
variable
  {X : Set A.Space} {Y : Set B.Space} (small : X = base u) (large : Y = base v)
  (slice : InjOn j X ∧ ⇑j '' X = {y ∈ Y | p y = 0})

include small large slice

theorem on_base :
    InjOn j (base u) ∧ ⇑j '' base u = {y ∈ base v | p y = 0} := by
  rw [← small,← large]
  exact slice

theorem preserves : v.total.comp j = u.total := by
  apply LinearMap.ext_on (base_spans u)
  intro x hx
  exact ((on_base small large slice).2.subset (mem_image_of_mem _ hx)).1.2.trans hx.2.symm

theorem faithful : InjOn j A.cone := by
  intro x hx y hy eq
  have hw : u.total x = u.total y := by
    rw [← preserves small large slice,LinearMap.comp_apply,LinearMap.comp_apply,eq]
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
  have ab := (on_base small large slice).1 ha hb (smul_right_injective _ pos.ne' eq)
  exact ex.trans (by rw [ab]; exact ey.symm)

theorem zero_face :
    ⇑j '' A.cone = {y ∈ B.cone | p y = 0} := by
  have baseEq := (on_base small large slice).2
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

theorem dimension :
    Module.finrank ℝ ↥(Submodule.span ℝ {y ∈ B.cone | p y = 0}) = A.count := by
  have span : Submodule.span ℝ A.cone = ⊤ :=
    top_unique ((base_spans u).symm.le.trans (Submodule.span_mono (fun _ hx => hx.1)))
  rw [← zero_face small large slice,Submodule.span_image,span,Submodule.map_top]
  exact LinearMap.finrank_range_of_inj (System.injective j (faithful small large slice))

omit small large slice

/-- An exact embedding of the normalized zero set is equivalent to a
linear embedding of the whole cone face preserving its normalization.
Injectivity on the slice forces injectivity on the entire span. -/
theorem face_iff :
    (InjOn j (base u) ∧ ⇑j '' base u = {y ∈ base v | p y = 0}) ↔
      Function.Injective j ∧ v.total.comp j = u.total ∧
        ⇑j '' A.cone = {y ∈ B.cone | p y = 0} := by
  constructor
  · intro h
    exact ⟨System.injective _ (faithful rfl rfl h),preserves rfl rfl h,zero_face rfl rfl h⟩
  · rintro ⟨inj,weight,image⟩
    refine ⟨inj.injOn,?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hy,hp⟩ := image.subset (mem_image_of_mem _ hx.1)
      exact ⟨⟨hy,(LinearMap.congr_fun weight x).trans hx.2⟩,hp⟩
    · rintro ⟨hy,hp⟩
      obtain ⟨x,hx,rfl⟩ := image.symm.subset ⟨hy.1,hp⟩
      exact ⟨x,⟨hx,(LinearMap.congr_fun weight x).symm.trans hy.2⟩,rfl⟩

end Slices

section Realizations
variable (small : L.states = base u) (large : R.states = base v)
  (slice : InjOn j L.states ∧ ⇑j '' L.states = {y ∈ R.states | p y = 0})
def proper (test : p ∈ R.effects) (observed : ∃ y ∈ B.cone, 0 < p y) : ProperFace A B where
  embed := j
  faithful := faithful small large slice
  effect := p
  nonneg := nonnegative large test
  face := zero_face small large slice
  possible := observed

end Realizations

section Pair
open PairTables
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : Set X} (C : WeightedChart A S) (T : LocalTables A A B)
  (e : X →ᵃ[ℝ] ℝ) (a : X)

local notation "sure" => (AffineMap.const ℝ X (1:ℝ))

/-- Opposite deterministic inputs give an observable disagreement. -/
theorem possible (ha : a ∈ S) (yes : e a = 1) (no : ∃ b ∈ S, e b = 0)
    (reads : ∀ z, p z = pairOdds C T z e (sure - e) + pairOdds C T z (sure - e) e) :
    ∃ z ∈ B.cone, 0 < p z := by
  have prep (x) (hx : x ∈ S) : ∃ u ∈ A.cone, C.coords u = (1,x) :=
    C.image.symm.subset ⟨1,zero_le_one,x,hx,(one_smul _ _).symm⟩
  obtain ⟨b,hb,hno⟩ := no
  obtain ⟨x,hx,cx⟩ := prep a ha
  obtain ⟨y,hy,cy⟩ := prep b hb
  obtain ⟨z,hz,h⟩ := T.prepare x hx y hy
  refine ⟨z,hz,?_⟩
  rw [reads,pairOdds_product C T cx cy h,pairOdds_product C T cx cy h]
  simp [yes,hno]

/-- The structure requested by the pair reconstruction uses the normalized zero face
for the particular disagreement outcome in these coordinates. -/
def pair_face (bit : L.states = base (weight C)) (pair : R.states = base v)
    (cal : v.total = total C T)
    (test : p ∈ R.effects) (selected : InjOn j L.states ∧ ⇑j '' L.states = {y ∈ R.states | p y = 0})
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
