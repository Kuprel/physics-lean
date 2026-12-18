import math.TestExtension

/-!
# Measurements and calibration shared by the finite reconstruction

The public reconstruction imports the readout proofs. These definitions
and basic lemmas come first so that the readout proofs can use them.
-/
namespace Theory.Reconstruction
noncomputable section
open StateCount ModelOperations Symmetries PairTables

/-- A linear image with a normalized slice gives convex mixtures on
that slice. Faithfulness of the map is unnecessary. -/
theorem convex_of_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {A : StateCount.System} (C : A.Space →ₗ[ℝ] ℝ × V)
    (image : C '' A.cone = {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, v = t • ((1 : ℝ), x)}) :
    Convex ℝ S := by
  have lift (x : V) (hx : x ∈ S) : ((1:ℝ),x) ∈ C '' A.cone := by
    rw [image]
    exact ⟨1,zero_le_one,x,hx,(one_smul ℝ _).symm⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,eu⟩ := lift x hx
  obtain ⟨v,hv,ev⟩ := lift y hy
  obtain ⟨t,_,z,hz,eq⟩ := image.subset
    ⟨a • u + b • v,A.plus (A.scale hu a ha) (A.scale hv b hb),rfl⟩
  rw [map_add,map_smul,map_smul,eu,ev] at eq
  have et : t = 1 := by simpa [hab] using (congrArg Prod.fst eq).symm
  rw [et,one_smul] at eq
  have out : a • x + b • y = z := congrArg Prod.snd eq
  exact out.symm ▸ hz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V}

/-- This is a separate condition on available tests. A12 requires exact
attainment only for discrimination of two preparations. -/
def UniformClosure {W : Type*} [AddCommGroup W] [Module ℝ W]
    (states : Set W) (tests : Set (Module.Dual ℝ W)) : Prop :=
  ∀ e : Module.Dual ℝ W, Set.MapsTo e states (Set.Icc 0 1) →
    (∀ ε : ℝ, 0 < ε → ∃ f ∈ tests, ∀ x ∈ states, |f x - e x| < ε) → e ∈ tests

theorem available_of_limits {W : Type*} [AddCommGroup W] [Module ℝ W]
    (O : Operations W) (approx : OperationalProperties.Approximation O) (closed : UniformClosure O.states O.effects) :
    ∀ e : Module.Dual ℝ W, Set.MapsTo e O.states (Set.Icc 0 1) → e ∈ O.effects :=
  fun e valid => closed e valid (approx e valid)

def UnitOnBase {A : StateCount.System} (w : Apart.Weight A) (C : WeightedChart A S) : Prop :=
  ∀ x ∈ Apart.base w, (C.coords x).1 = 1

def ConstantLabel {X I : Type*} (K : Set X) (label : X → I) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, label x = label y
end
end Theory.Reconstruction
