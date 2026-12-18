import physics.ProbabilityChart
import physics.SharpReadout

namespace Theory.Reconstruction
noncomputable section
open Set StateCount Laboratory Symmetries StateFromTests

universe u

structure ReferenceBit (F : ℕ → System) where
  T : Tomography F
  L : Labs T
  D : Dynamics L
  A : Type u
  J : Type u
  P : Type u
  U : Type u
  E : Experiment A (observed D 2).states J P U
  n : ℕ
  tests : Fin n → U
  p : Fin n → Module.Dual ℝ (F 2).Space
  reads : ∀ x : (observed D 2).states, ∀ i, p i x.val = E.bit x (tests i)
  a4 : Axioms.BitCoordinates E tests
  a5 : Axioms.A6 E tests

namespace ReferenceBit
variable {F : ℕ → System} (m : ReferenceBit F)

/-- All the fields here are conclusions of the probability construction. -/
structure Reduction where
  plane : Submodule ℝ (EuclideanSpace ℝ (Fin m.n))
  states : Set plane
  chart : WeightedChart (F 2) states
  shape : FiniteShape states
  weight : (WeightedReachability.weight chart).total = (m.L.tests 2).total
  image : chart.coords '' (observed m.D 2).states = (fun v => ((1 : ℝ),v)) '' states
  decode : plane →ᵃ[ℝ] EuclideanSpace ℝ (Fin m.n)
  faithful : Function.Injective decode
  measured : ∀ x : (observed m.D 2).states,
    decode (chart.coords x.val).2 = BitGeometry.points m.E m.tests x

theorem exists_reduction : Nonempty m.Reduction := by
  obtain ⟨plane,states,chart,shape,weight,image,a,inj,eq⟩ :=
    ProbabilityChart.measured (m.L.tests 2).weight m.E m.tests m.p m.reads m.a4 m.a5
  exact ⟨⟨plane,states,chart,shape,weight,image,a,inj,eq⟩⟩
end ReferenceBit

/-- Choose the origin together with the controls. An arbitrary reduction
may place the origin away from the common fixed point of the controls. -/
structure Measurements (F : ℕ → System) extends ReferenceBit.{u} F where
  reduction : toReferenceBit.Reduction

namespace Measurements
variable {F : ℕ → System} (m : Measurements F)

abbrev Space := ↥m.reduction.plane

theorem calibrated : UnitOnBase (m.L.tests 2).weight m.reduction.chart :=
  (ProbabilityChart.unit_iff (m.L.tests 2).weight m.reduction.chart).mp m.reduction.image

def bit (a6 : Axioms.BitCompleteness (observed m.D 2)) :
    CompleteReadouts.Complete (observed m.D 2) 2 :=
  Classical.choice (SharpReadout.measured m.D m.E m.tests m.p m.reads m.a4 m.a5 a6)
end Measurements
end
end Theory.Reconstruction
