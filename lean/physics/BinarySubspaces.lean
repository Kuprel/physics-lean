import math.BinaryObservations
import physics.TestExtension
import math.ObservedTests
import physics.OrderedLaboratories

/-!
# Binary readouts in the finite laboratory family

Multiplicativity at 1 × 1 bounds the number of normalized one-level
preparations. A sharp test and its complement make a complete two-outcome
readout, so the existing subspace rule applies with the complement omitted.
This argument uses no rotation of a preferred readout.
-/
namespace Theory.BinarySubspaces
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables

variable {F : ℕ → StateCount.System} {T : Tomography F}
    {L : Labs T} (D : Dynamics L)

/-- Apply just the OmissionFace clause of the family subspace rule to this
particular readout. No assumption about the other available tests. -/
theorem omit_complement (rem : TestExtension.Subspaces (observed D))
    (e : Module.Dual ℝ (F 2).Space) (he : e ∈ (observed D 2).effects)
    {x y : (F 2).Space} (hx : x ∈ (observed D 2).states) (no : e x = 0)
    (hy : y ∈ (observed D 2).states) (yes : e y = 1) :
    ∃ j, Axioms.OmissionFace (observed D 1) (observed D 2) ((L.tests 2).total - e) j := by
  let p := (L.tests 2).total - e
  have hp : p ∈ (observed D 2).effects := (L.tests 2).complement e he
  have read (a) (ha : a ∈ (observed D 2).states) : p a = 1 - e a := by
    change (L.tests 2).total a - e a = _
    rw [show (L.tests 2).total a = 1 from ha.2]
  obtain ⟨j,h15,_⟩ := rem 1 le_rfl ![x,y] ![p,e]
    (by intro i; fin_cases i; exact hx; exact hy)
    (by intro i; fin_cases i; exact hp; exact he)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [read x hx,read y hy,no,yes])
    (by intro a ha; simp [Fin.sum_univ_two,read a ha])
  exact ⟨j,h15⟩

/-- Uniqueness for the original lab tests, before introducing the chart,
test limit closure or pure-state reachability. -/
theorem unique_yes (rem : TestExtension.Subspaces (observed D))
    (e : Module.Dual ℝ (F 2).Space) (he : e ∈ (observed D 2).effects)
    (no : ∃ x ∈ (observed D 2).states, e x = 0) :
    {y ∈ (observed D 2).states | e y = 1}.Subsingleton := by
  obtain ⟨x,hx,h0⟩ := no
  intro y hy z hz
  obtain ⟨j,h15⟩ := omit_complement D rem e he hx h0 hy.1 hy.2
  refine OrderedLaboratories.single_level_face (observed D 2) (observed D 1)
    (one_state D) e _ j h15 ?_ hy hz
  intro a ha
  exact congrArg (· - e a) (show (L.tests 2).total a = 1 from ha.2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S)

/-- The same uniqueness in the coordinates used by the counted model. -/
theorem single_level_face (rem : TestExtension.Subspaces (observed D))
    (cal : UnitOnBase (L.tests 2).weight C) : Single L C := by
  rintro e he ⟨a,ha,h0⟩ b ⟨hb,hb1⟩ c ⟨hc,hc1⟩
  obtain ⟨x,hx,ex⟩ := preparation D C cal ha
  obtain ⟨y,hy,ey⟩ := preparation D C cal hb
  obtain ⟨z,hz,ez⟩ := preparation D C cal hc
  have eq := unique_yes D rem (homog C e) he ⟨x,hx,(homog_unit C e ex).trans h0⟩
    ⟨hy,(homog_unit C e ey).trans hb1⟩ ⟨hz,(homog_unit C e ez).trans hc1⟩
  exact congrArg Prod.snd (ey.symm.trans ((congrArg C.coords eq).trans ez))

end
end Theory.BinarySubspaces
