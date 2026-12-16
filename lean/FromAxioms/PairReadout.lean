import FromAxioms.CompleteReadouts

/-!
# The agreement face of a pair from two ordinary omissions

Order the four readout cells as 01, 10, 00, 11. First omit 01 and
then omit the restriction of 10 to that three-level face. This determines
an embedding of the bit without asking for a separate A15 instance
for the coarse-grained disagreement test.
-/
namespace FromAxioms.PairReadout
noncomputable section
open Set StateCount CompleteReadouts ModelOperations QuantumTheory SourceNode

section Composition
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {A : Operations V} {B : Operations W} {R : Operations Z}
  {i : V →ₗ[ℝ] W} {j : W →ₗ[ℝ] Z}

theorem combine {p q : Module.Dual ℝ Z} {e : Module.Dual ℝ W}
    (hp : p ∈ R.effects) (hq : q ∈ R.effects)
    (outer : A15 B R p j) (inner : A15 A B e i)
    (eq : ∀ y ∈ B.states, e y = q (j y)) :
    A15 A R (p + q) (j ∘ₗ i) := by
  have into : MapsTo i A.states B.states :=
    fun _ hx => (inner.2.subset (mem_image_of_mem _ hx)).1
  refine ⟨outer.1.comp inner.1 into,?_⟩
  change (⇑j ∘ ⇑i) '' A.states = _
  rw [image_comp,inner.2]
  ext z
  constructor
  · rintro ⟨y,⟨hy,ey⟩,rfl⟩
    obtain ⟨hz,p0⟩ := outer.2.subset (mem_image_of_mem _ hy)
    exact ⟨hz,by rw [LinearMap.add_apply,p0,← eq _ hy,ey,add_zero]⟩
  · rintro ⟨hz,zero⟩
    rw [LinearMap.add_apply] at zero
    have pp := (R.valid _ hp hz).1
    have pq := (R.valid _ hq hz).1
    obtain ⟨y,hy,rfl⟩ := outer.2.symm.subset ⟨hz,by linarith⟩
    exact ⟨y,⟨hy,by rw [eq _ hy]; linarith⟩,rfl⟩

theorem restrict_test (into : MapsTo i A.states B.states)
    (outer : A16 B R j) (inner : A16 A B i) : A16 A R (j ∘ₗ i) := by
  intro e he
  obtain ⟨f,hf,ef⟩ := outer e he
  obtain ⟨g,hg,fg⟩ := inner f hf
  exact ⟨g,hg,fun x hx => (ef _ (into hx)).trans (fg x hx)⟩

theorem extend (into : MapsTo i A.states B.states)
    (outer : A17 B R j) (inner : A17 A B i) : A17 A R (j ∘ₗ i) := by
  intro g hg
  obtain ⟨f,hf,fg⟩ := inner g hg
  obtain ⟨u,hu,uf⟩ := outer f hf
  exact ⟨u,hu,fun x hx => (uf _ (into hx)).trans (congrArg j (fg x hx))⟩

/-- A18 along this chain applies to a change stabilizing both faces.
Stabilizing the smaller one by itself is a different condition. -/
theorem restrict_change (into : MapsTo i A.states B.states) (inj : InjOn j B.states)
    (outer : A18 B R j) (inner : A18 A B i)
    {f : Module.End ℝ Z} (hf : f ∈ R.changes)
    (big : ⇑f '' (⇑j '' B.states) = ⇑j '' B.states)
    (small : ⇑f '' (⇑(j ∘ₗ i) '' A.states) = ⇑(j ∘ₗ i) '' A.states) :
    ∃ g ∈ A.changes, ∀ x ∈ A.states, f (j (i x)) = j (i (g x)) := by
  obtain ⟨u,hu,eq⟩ := outer f hf big
  have fixed : ⇑u '' (⇑i '' A.states) = ⇑i '' A.states := by
    apply inj.image (show ⇑u '' (⇑i '' A.states) ⊆ B.states from
      image_subset_iff.mpr (fun _ hx => moves B hu (into.image_subset hx))) into.image_subset
    change ⇑f '' ((⇑j ∘ ⇑i) '' A.states) = (⇑j ∘ ⇑i) '' A.states at small
    rw [image_comp] at small
    rw [← small,image_image (⇑j) (⇑u),image_image (⇑f) (⇑j)]
    exact image_congr fun _ hx => (eq _ (into.image_subset hx)).symm
  obtain ⟨g,hg,ug⟩ := inner u hu fixed
  exact ⟨g,hg,fun x hx => (eq _ (into hx)).trans (congrArg j (ug x hx))⟩

end Composition

variable {F : ℕ → StateCount.System} (O : Family F)

/-- The full shared embedding has test restriction and control extension. -/
theorem two_omissions (rem : TestExtension.Subspaces O) (Q : Complete (O 4) 4) :
    ∃ j, A15 (O 2) (O 4) (Q.p 0 + Q.p 1) j ∧
      A16 (O 2) (O 4) j ∧ A17 (O 2) (O 4) j := by
  obtain ⟨j,h15,h16,h17,_,U,read⟩ := omit_first O rem (k := 3) (by decide) Q
  obtain ⟨i,k15,k16,k17,_⟩ := omit_first O rem (k := 2) (by decide) U
  have into : MapsTo i (O 2).states (O 3).states :=
    fun _ hx => (k15.2.subset (mem_image_of_mem _ hx)).1
  exact ⟨_,combine (Q.test 0) (Q.test 1) h15 k15 (read 0),
    restrict_test into h16 k16,extend into h17 k17⟩

/-- The two cross outcomes precede the equal outcomes. -/
def order : Fin 4 ≃ Fin 2 × Fin 2 :=
  ((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans (@finProdFinEquiv 2 2).symm

theorem disagreement (rem : TestExtension.Subspaces O)
    (X Y : Complete (O 2) 2) (J : Joint X Y (O 4)) :
    ∃ Q : Complete (O 4) 4, ∃ j, A15 (O 2) (O 4) (Q.p 0 + Q.p 1) j ∧
      A16 (O 2) (O 4) j ∧ A17 (O 2) (O 4) j ∧
      ∀ z : (O 4).states, (Q.p 0 + Q.p 1) z.val =
        J.E.both z 0 1 + J.E.both z 1 0 := by
  obtain ⟨Q,hq⟩ := product X Y J order
  obtain ⟨j,h15,h16,h17⟩ := two_omissions O rem Q
  refine ⟨Q,j,h15,h16,h17,fun z => ?_⟩
  rw [LinearMap.add_apply,hq,hq,show order 0 = (0,1) by decide,show order 1 = (1,0) by decide]

end
end FromAxioms.PairReadout
