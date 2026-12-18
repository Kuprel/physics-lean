import math.ProbabilityChart
import physics.WeightedReachability
import physics.TestExtension
import math.ObservedTests

namespace Theory.ProbabilityChart
noncomputable section
open Set StateCount Apart StateFromTests WeightedReachability Symmetries

variable {A : StateCount.System} (w : Weight A)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V]

/-- The finite test list is the same list in BitCoordinates, A6 and the laboratory.
The displayed equality is the only identification of their readings. -/
theorem measured {S J T U : Type*} (E : Experiment S (base w) J T U)
    {n : ℕ} (tests : Fin n → U) (p : Fin n → Module.Dual ℝ A.Space)
    (matchReadings : ∀ x : base w, ∀ i, p i x.val = E.bit x (tests i))
    (a4 : Axioms.BitCoordinates E tests) (a5 : Axioms.A6 E tests) :
    ∃ (D : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (K : Set D) (C : WeightedChart A K),
      FiniteShape K ∧ (weight C).total = w.total ∧
      C.coords '' base w = (fun v => ((1:ℝ),v)) '' K ∧
      ∃ a : D →ᵃ[ℝ] EuclideanSpace ℝ (Fin n), Function.Injective a ∧
        ∀ x : base w, a (C.coords x.val).2 = BitGeometry.points E tests x := by
  letI := a4.2
  let q := (BitGeometry.euclidean n).toLinearMap.comp (LinearMap.pi p)
  have eq (x : base w) : q x.val = BitGeometry.points E tests x :=
    congrArg (BitGeometry.euclidean n) (funext (matchReadings x))
  have sep : InjOn q (base w) := by
    intro x hx y hy h
    exact congrArg Subtype.val (((BitGeometry.euclidean n).injective.comp a4.1)
      ((eq ⟨x,hx⟩).symm.trans (h.trans (eq ⟨y,hy⟩))))
  have img : q '' base w = range (BitGeometry.points E tests) := by
    ext u
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(eq _).symm⟩,
      by rintro ⟨x,rfl⟩; exact ⟨_,x.property,eq x⟩⟩
  have compact : IsCompact (q '' base w) := by
    rw [img,BitGeometry.points,range_comp]
    exact (BitGeometry.compact E tests a5).image (BitGeometry.euclidean n).continuous_of_finiteDimensional
  obtain ⟨D,K,C,shape,unit,image,a,inj,back⟩ :=
    reduce w q sep (Set.nonempty_coe_sort.mp inferInstance) compact
  exact ⟨D,K,C,shape,unit,image,a,inj,fun x => (back _ x.property).trans (eq x)⟩
end
end Theory.ProbabilityChart
