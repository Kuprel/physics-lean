import FromAxioms.BinarySubspaces

/-!
# Exact discrimination of two preparations

Only the following special case of optimizing a binary experiment is
needed for the bit geometry. When two preparations can be distinguished
with arbitrarily small error, some available test distinguishes them
perfectly. The test need not realize any specified values elsewhere.
-/
namespace FromAxioms.BinaryDiscrimination
noncomputable section
open Set StateCount ModelOperations Laboratory Reconstruction PairTables

/-- The endpoint clause of A12, also useful in isolation. -/
abbrev Attains {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W) :=
  SourceNode.Attainment O

/-- Compactness of just the two probability readings suffices. -/
theorem of_compact {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    (compact : ∀ x ∈ O.states, ∀ y ∈ O.states,
      IsCompact ((fun e : Module.Dual ℝ W => (e x, e y)) '' O.effects)) :
    Attains O := by
  intro x hx y hy approx
  let K := (fun e : Module.Dual ℝ W => (e x, e y)) '' O.effects
  obtain ⟨f,hf,_⟩ := approx 1 one_pos
  obtain ⟨_,⟨g,hg,rfl⟩,best⟩ := (compact x hx y hy).exists_isMaxOn
    (show K.Nonempty from ⟨_,mem_image_of_mem _ hf⟩)
    (continuous_snd.sub continuous_fst).continuousOn
  have sharp : 1 ≤ g y - g x := by
    by_contra! lt
    obtain ⟨e,he,hx',hy'⟩ := approx ((1-(g y-g x))/2) (by linarith)
    have : e y - e x ≤ g y - g x := best (mem_image_of_mem _ he)
    linarith
  have gx := (O.valid _ hg hx).1
  have gy := (O.valid _ hg hy).2
  exact ⟨g,hg,by linarith,by linarith⟩

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
    (D : Dynamics L)

/-- If an affine rule separates the midpoint of two inputs from a
third, A12 supplies an exact discriminator for that pair. Linearity
forces it to say yes on both original inputs. -/
theorem unique (a12 : SourceNode.A12 (observed D 2))
    (rem : TestExtension.Subspaces (observed D))
    (e : Module.Dual ℝ (F 2).Space) (valid : MapsTo e (observed D 2).states (Icc 0 1))
    {x y z : (F 2).Space}
    (hx : x ∈ (observed D 2).states) (hy : y ∈ (observed D 2).states)
    (hz : z ∈ (observed D 2).states) (ex : e x = 1) (ey : e y = 1) (ez : e z = 0) :
    x = y := by
  let m := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hm : m ∈ (observed D 2).states :=
    Apart.base_convex (L.tests 2).weight hx hy (by norm_num) (by norm_num) (by norm_num)
  have em : e m = 1 := by norm_num [m,ex,ey]
  obtain ⟨g,hg,gz,gm⟩ := a12.distinguish valid hz hm ez em
  have gx := ((observed D 2).valid g hg hx).2
  have gy := ((observed D 2).valid g hg hy).2
  simp only [m,map_add,map_smul,smul_eq_mul] at gm
  exact BinarySubspaces.unique_yes D rem g hg ⟨z,hz,gz⟩ ⟨hx,by linarith⟩ ⟨hy,by linarith⟩

theorem sure_yes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S)
    (a12 : SourceNode.A12 (observed D 2))
    (cal : UnitOnBase (L.tests 2).weight C) (rem : TestExtension.Subspaces (observed D)) :
    BitAxioms.SureYesIsUnique S := by
  rintro g r valid ⟨a,ha,h0⟩ b hb c hc h1 h2
  let e : V →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ V r
  obtain ⟨x,hx,ex⟩ := BinarySubspaces.preparation D C cal ha
  obtain ⟨y,hy,ey⟩ := BinarySubspaces.preparation D C cal hb
  obtain ⟨z,hz,ez⟩ := BinarySubspaces.preparation D C cal hc
  have eq := unique D a12 rem (homog C e) (valid_rule T L C D cal e valid)
    hy hz hx ((homog_unit C e ey).trans h1) ((homog_unit C e ez).trans h2)
    ((homog_unit C e ex).trans h0)
  exact congrArg Prod.snd (ey.symm.trans ((congrArg C.coords eq).trans ez))

end
end FromAxioms.BinaryDiscrimination
