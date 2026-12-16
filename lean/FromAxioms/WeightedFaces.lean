import FromAxioms.SourceReconstruction

/-!
# From the normalized A15 face to a proper face of the weighted cone

Scale the same embedding and the same physical outcome. The embedding
automatically preserves total weight, even if the two normalizations
were initially given by unrelated linear functionals.
-/
namespace FromAxioms.WeightedFaces
open StateCount SourceNode ModelOperations Apart Reconstruction
noncomputable section

section Cone
variable {A B : System} (L : Operations A.Space) (R : Operations B.Space)
    (u : Weight A) (v : Weight B) (left : L.states = base u) (right : R.states = base v)
    (p : Module.Dual ℝ B.Space) (j : A.Space →ₗ[ℝ] B.Space) (a15 : A15 L R p j)

include left right a15 in
theorem transfer {x : A.Space} (hx : x ∈ A.cone) :
    j x ∈ B.cone ∧ p (j x) = 0 ∧ v.total (j x) = u.total x := by
  by_cases h : x = 0
  · simp only [h,map_zero,and_self,eq_self,and_true]
    exact B.zero
  obtain ⟨a,ha,eq⟩ := normalize u hx h
  have im := a15.2.subset (Set.mem_image_of_mem j (left.symm.subset ha))
  have hb := right.subset im.1
  have hn := (u.pos x hx h).le
  have mapped := congrArg j eq
  rw [map_smul] at mapped
  rw [mapped,map_smul,map_smul,im.2,hb.2,smul_eq_mul,smul_eq_mul,mul_zero,mul_one]
  exact ⟨B.scale hb.1 _ hn,rfl,rfl⟩

include left right a15 in
theorem faithful : Set.InjOn j A.cone := by
  intro x hx y hy e
  have weight : u.total x = u.total y := by
    rw [← (transfer L R u v left right p j a15 hx).2.2,
      ← (transfer L R u v left right p j a15 hy).2.2,e]
  by_cases h : x = 0
  · rw [h,map_zero] at weight
    exact h.trans (by
      by_contra h'
      exact (u.pos y hy (Ne.symm h')).ne weight)
  have h' : y ≠ 0 := by
    intro hz
    rw [hz,map_zero] at weight
    exact (u.pos x hx h).ne' weight
  obtain ⟨a,ha,ea⟩ := normalize u hx h
  obtain ⟨b,hb,eb⟩ := normalize u hy h'
  rw [weight] at ea
  have m := (u.pos y hy h').ne'
  have scaled := (congrArg j ea).symm.trans (e.trans (congrArg j eb))
  rw [map_smul,map_smul] at scaled
  have eq := a15.1 (left.symm.subset ha) (left.symm.subset hb) (smul_right_injective _ m scaled)
  exact ea.trans (by rw [eq]; exact eb.symm)

include left right a15 in
theorem onto : j '' A.cone = {x ∈ B.cone | p x = 0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hc,hp,_⟩ := transfer L R u v left right p j a15 hx
    exact ⟨hc,hp⟩
  · rintro ⟨hy,hp⟩
    by_cases h : y = 0
    · exact ⟨0,A.zero,(map_zero _).trans h.symm⟩
    obtain ⟨b,hb,eb⟩ := normalize v hy h
    have hz := v.pos y hy h
    have eq := congrArg p eb
    rw [hp,map_smul,smul_eq_mul] at eq
    have zero := (mul_eq_zero.mp eq.symm).resolve_left hz.ne'
    obtain ⟨a,ha,ea⟩ := a15.2.symm.subset ⟨right.symm.subset hb,zero⟩
    refine ⟨v.total y • a,A.scale (left.subset ha).1 _ hz.le,?_⟩
    rw [map_smul,ea]
    exact eb.symm

def proper (avail : p ∈ R.effects) (fires : ∃ b ∈ R.states, 0 < p b)
    (face : A15 L R p j) : ProperFace A B where
  embed := j
  faithful := faithful L R u v left right p j face
  effect := p
  nonneg := by
    intro b hb
    by_cases h : b = 0
    · simp [h]
    obtain ⟨a,ha,ea⟩ := normalize v hb h
    have he := congrArg p ea
    rw [map_smul,smul_eq_mul] at he
    rw [he]
    exact mul_nonneg (v.pos b hb h).le (R.valid _ avail (right.symm.subset ha)).1
  face := onto L R u v left right p j face
  possible := by
    obtain ⟨b,hb,h⟩ := fires
    exact ⟨b,(right.subset hb).1,h⟩

end Cone

section Levels
variable {F : ℕ → System} (T : Laboratory.Tomography F) (L : Laboratory.Labs T)
    (D : Dynamics L)

/-- The meaning of an available complete distinguishing readout at
each size. No embedding or dimension comparison is part of this datum. -/
def readouts : Prop := ∀ k : ℕ, 1 ≤ k →
  ∃ (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space),
    (∀ i, x i ∈ (observed D (k+1)).states) ∧
    (∀ i, p i ∈ (observed D (k+1)).effects) ∧
    (∀ i j, p i (x j) = if i = j then 1 else 0) ∧
    (∀ y ∈ (observed D (k+1)).states, ∑ i, p i y = 1)

theorem adjacent (available : readouts T L D)
    (faces : TestExtension.Subspaces (observed D)) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (ProperFace (F k) (F (k+1))) := by
  obtain ⟨x,p,hx,hp,eq,complete⟩ := available k hk
  obtain ⟨j,face,_⟩ := faces k hk x p hx hp eq complete
  exact ⟨proper (observed D k) (observed D (k+1))
    (L.tests k).weight (L.tests (k+1)).weight rfl rfl (p 0) j (hp 0)
    ⟨x 0,hx 0,by simp [eq]⟩ face⟩

def hierarchy (available : readouts T L D) (faces : TestExtension.Subspaces (observed D))
    (k : ℕ) (hk : 1 ≤ k) : ProperFace (F k) (F (k+1)) :=
  Classical.choice (adjacent T L D available faces k hk)

end Levels
end
end FromAxioms.WeightedFaces
