import math.BinaryDiscrimination
import physics.BinarySubspaces

namespace Theory.BinaryDiscrimination
noncomputable section
open Set StateCount ModelOperations Laboratory Reconstruction PairTables

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
    (D : Dynamics L)

/-- If an affine rule separates the midpoint of two inputs from a
third, BitCompleteness supplies an exact discriminator for that pair. Linearity
forces it to say yes on both original inputs. -/
theorem unique (a6 : Axioms.BitCompleteness (observed D 2))
    (rem : BinarySubspaces.ZeroFaces (observed D))
    (e : Module.Dual ℝ (F 2).Space) (valid : MapsTo e (observed D 2).states (Icc 0 1))
    {x y z : (F 2).Space}
    (hx : x ∈ (observed D 2).states) (hy : y ∈ (observed D 2).states)
    (hz : z ∈ (observed D 2).states) (ex : e x = 1) (ey : e y = 1) (ez : e z = 0) :
    x = y :=
  (singleton_iff (observed D 2) (Apart.base_convex (L.tests 2).weight) a6.approx a6.attain).mp
    (BinarySubspaces.unique_yes D rem) e valid ⟨z,hz,ez⟩ ⟨hx,ex⟩ ⟨hy,ey⟩

theorem sure_yes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S)
    (a6 : Axioms.BitCompleteness (observed D 2))
    (cal : UnitOnBase (L.tests 2).weight C) (rem : BinarySubspaces.ZeroFaces (observed D)) :
    BitAxioms.SureYesIsUnique S := by
  rintro g r valid ⟨a,ha,h0⟩ b hb c hc h1 h2
  let e : V →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ V r
  obtain ⟨x,hx,ex⟩ := BinarySubspaces.preparation D C cal ha
  obtain ⟨y,hy,ey⟩ := BinarySubspaces.preparation D C cal hb
  obtain ⟨z,hz,ez⟩ := BinarySubspaces.preparation D C cal hc
  have eq := unique D a6 rem (homog C e) (valid_rule T L C D cal e valid)
    hy hz hx ((homog_unit C e ey).trans h1) ((homog_unit C e ez).trans h2)
    ((homog_unit C e ex).trans h0)
  exact congrArg Prod.snd (ey.symm.trans ((congrArg C.coords eq).trans ez))
end
end Theory.BinaryDiscrimination
