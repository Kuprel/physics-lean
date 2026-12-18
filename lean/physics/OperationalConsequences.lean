import math.ControlOrbits
import physics.StateFromTests
import physics.Readout
import math.LocalGates
import math.IdleRegisters

/-! # First consequences of the operational premises -/

open Theory.OperationalProperties Theory.Axioms

namespace Theory.Axioms
open Theory Theory.ModelOperations Theory.QuantumTheory
open Set Filter Topology
open scoped NNReal
noncomputable section

section Apparatus
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

variable {O}

theorem BitCompleteness.approx (h : BitCompleteness O) : Approximation O := h.1

theorem BitCompleteness.attain (h : BitCompleteness O) : Attainment O := h.2

/-- A valid rule reaching both endpoints gives an actual discriminator
on the same pair, without assuming closure of all available tests. -/
theorem BitCompleteness.distinguish (h : BitCompleteness O) {e : Module.Dual ℝ V}
    (valid : MapsTo e O.states (Icc 0 1)) {x y : V}
    (hx : x ∈ O.states) (hy : y ∈ O.states) (ex : e x = 0) (ey : e y = 1) :
    ∃ g ∈ O.effects, g x = 0 ∧ g y = 1 := by
  apply h.attain x hx y hy
  intro ε hε
  obtain ⟨f,hf,close⟩ := h.approx e valid ε hε
  exact ⟨f,hf,by linarith [(abs_lt.mp (close x hx)).2],
    by linarith [(abs_lt.mp (close y hy)).1]⟩
end Apparatus

section Composite
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- The finite list contains an actual test with two different readings. -/
theorem BitCoordinates.distinguishes (h : BitCoordinates E tests) :
    ∃ x y i, E.bit x (tests i) ≠ E.bit y (tests i) := by
  letI := h.2
  obtain ⟨x,y,ne⟩ := exists_pair_ne B
  obtain ⟨i,diff⟩ := Function.ne_iff.mp (h.1.ne ne)
  exact ⟨x,y,i,diff⟩

theorem state_separation (h4 : A9 E) (h5 : ConditionalStates E)
    (h7 : BitCoordinates E tests) (h8 : A6 E tests) (h9 : A11 E) : StateSeparation E :=
  StateFromTests.separation E tests h4 h5 h7 h8 h9
end Composite

section Controls
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V))

variable {ρ} {S : Set V}

/-- The endpoint of an operator path is an actual control. -/
theorem PureTransport.endpoint (h : PureTransport ρ S) :
    ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, ∃ g, ρ g x = y := by
  intro x hx y hy
  obtain ⟨⟨_,g,rfl⟩,_,move⟩ := h x hx y hy
  exact ⟨g,move⟩

theorem PureTransport.single (h : PureTransport ρ S) :
    ControlAssumptions.Single S (ControlAssumptions.controlOrbit ρ) :=
  (ControlAssumptions.single_orbit_iff ρ).mpr h.endpoint

theorem PureTransport.sectorwise {I : Type*} (h : PureTransport ρ S) (sector : V → I) :
    Sectorwise ρ S sector := fun x hx y hy _ => h x hx y hy
end Controls

section Omission
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)

/-- The same j must witness all five clauses for a fixed omitted outcome.
This equivalence assembles the full conclusion once test extension is proved. -/
theorem same_embedding :
    OmitOutcome.Subsystem L R p j ↔
    OmissionFace L R p j ∧ test_extension L R j ∧ A19 L R j ∧ A20 L R j ∧ A21 L R j := by
  constructor
  · intro h
    exact ⟨⟨h.faithful,h.face⟩,h.extendTest,h.restrictTest,h.extend,h.restrict⟩
  · rintro ⟨⟨hi,hf⟩,he,hr,ht,hu⟩
    exact ⟨hi,hf,ht,hu,he,hr⟩
end Omission

section FiniteOmissions
variable {F : ℕ → StateCount.System} {O : Family F}

/-- The one-step rule is the case of a chain of length one. -/
theorem A21.one_step (h : A21.finite O) (n : ℕ) (hn : 1 ≤ n)
    (p : Module.Dual ℝ (F (n+1)).Space) (j : (F n).Space →ₗ[ℝ] (F (n+1)).Space)
    (face : OmissionFace (O n) (O (n+1)) p j) (extend : A20 (O n) (O (n+1)) j) :
    A21 (O n) (O (n+1)) j :=
  h n hn _ _ (A21.Chain.step A21.Chain.start face extend)

/-- A change preserving the final face can move the intermediate one. -/
theorem A21.two_steps (h : A21.finite O) (n : ℕ) (hn : 1 ≤ n)
    (p : Module.Dual ℝ (F (n+2)).Space) (j : (F (n+1)).Space →ₗ[ℝ] (F (n+2)).Space)
    (face : OmissionFace (O (n+1)) (O (n+2)) p j) (extend : A20 (O (n+1)) (O (n+2)) j)
    (q : Module.Dual ℝ (F (n+1)).Space) (i : (F n).Space →ₗ[ℝ] (F (n+1)).Space)
    (small : OmissionFace (O n) (O (n+1)) q i) (lift : A20 (O n) (O (n+1)) i) :
    A21 (O n) (O (n+2)) (j ∘ₗ i) :=
  h n hn _ _ (.step (.step .start small lift) face extend)

end FiniteOmissions
end
end Theory.Axioms
