import math.ControlSettings
import math.ControlComposition
import math.IdlePlacement

/-!
# General physical laws

These predicates describe preparations, tests, controls, inertial records,
clocks and spectra. Theorems take the applicable laws as hypotheses.
Conditions on specific experiments have E identifiers in `Theory.ExperimentalConditions`.
The registry in `../results.tsv` lists both families.

Composition is a theorem of the operations model in `math.ControlComposition`.
The inverse result in finite reconstruction uses closure of the controls
on the same system.
-/

namespace Theory.Axioms
open Theory ModelOperations QuantumTheory OperationalProperties
open Set Filter Topology
open scoped NNReal
noncomputable section

/-! ## Preparations and tests · A1–A3 -/

section Experiments
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
  {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- A1. Closure of normalized preparations under an arbitrary probability mixture. -/
def A1 : Prop := Convex ℝ O.states

/-- A2. Run an available test after an allowed change. -/
def A2 : Prop :=
  ∀ g ∈ O.changes, ∀ e ∈ O.effects, e ∘ₗ g ∈ O.effects

/-- A3. Every subset of the recorded outcomes is an available binary test.
Use the readout calibrated by the register's local outcomes. -/
def A3 {ι : Type*} [Fintype ι] (C : V →ₗ[ℝ] Matrix ι ι ℂ) : Prop :=
  ∀ p : ι → ℝ, (∀ i, p i = 0 ∨ p i = 1) →
    ∃ e ∈ O.effects, ∀ x ∈ O.states, e x = ∑ i, p i * (C x i i).re

end Experiments

/-! ## A reference bit · A4–A8 -/

section BitCoordinates
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- A4, separation by a finite list of bit tests. -/
def A4 : Prop := Function.Injective (StateFromTests.coords E tests)

/-- A5, existence of at least two bit preparations. -/
@[reducible]
def A5 (B : Type*) : Prop := Nontrivial B

/-- BitCoordinates. The finite list distinguishes all states of a nontrivial bit. -/
def BitCoordinates : Prop := A4 E tests ∧ A5 B

/-- A6. Sequential closure in those probability coordinates. -/
def A6 : Prop := IsSeqClosed (range (StateFromTests.coords E tests))

end BitCoordinates

section Bit
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- A7. The error is uniform over all preparations. -/
def A7 : Prop := Approximation O

/-- A8. An arbitrarily distinguishable pair admits an exact test. -/
def A8 : Prop := Attainment O

/-- Bit measurement completeness. Exactness concerns only the
two specified preparations. Other probabilities need not be attained. -/
def BitCompleteness : Prop := A7 O ∧ A8 O

end Bit

/-! ## Composite systems · A9–A11 -/

section JointMeasurements
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)

/-- A9. Any specified local states occur together as marginals. -/
def A9 : Prop := ∀ s b, ∃ z, E.left z = s ∧ E.right z = b

/-- A10. A single conditional state reproduces the entire row of joint tests
for one event of probability `p`. `ConditionalStates` asks for it when `0 < p`. -/
def A10 (read : B → U → ℝ) (p : ℝ) (row : U → ℝ) : Prop :=
  ∃ u, ∀ f, row f = p * read u f

/-- Apply the same rule to both labels. On a calibrated table the second
case follows from the first by grouping the complementary event. -/
def ConditionalStates : Prop := ∀ z e, let p := E.read (E.left z) e
  (0 < p → A10 E.bit p (E.both z e)) ∧
  (p < 1 → A10 E.bit (1-p) (fun f => E.bit (E.right z) f - E.both z e f))

/-- A11. Equality of all local joint probabilities identifies the composite.
Including the two single-party marginals gives the full binary tables. -/
def A11 : Prop := ∀ z w, E.read (E.left z) = E.read (E.left w) →
  E.bit (E.right z) = E.bit (E.right w) → E.both z = E.both w → z = w

end JointMeasurements

/-! ## Physical controls · A12–A14 -/

section Controls
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V))

/-- A12, closure of the actual transformations in operator norm. -/
def A12 (devices : Set (V →L[ℝ] V)) : Prop := IsClosed devices

/-- ClosedControls. When the action lists exactly the devices, close its image. -/
def ClosedControls : Prop := A12 (range ρ)

/-- A13. The connecting control can be reached from the identity. -/
def A13 (x y : V) : Prop :=
  ∃ g : range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : range ρ) g ∧ g.val x = y

/-- Every pure preparation can be reached from every other by such a path. -/
def PureTransport (S : Set V) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, A13 ρ x y

end Controls

section Registers
open Matrix Universal ManyBitPauli ManyTables ManyBits TableLocality RegisterPair PairWigner
open StateAutomorphisms PairGates PairGroup KadisonWigner UnitaryActions
open scoped Kronecker ComplexOrder TensorProduct
variable {F : ℕ → StateCount.System} (T : Tables F) (O : Family F)

/-- A14. Extend a device on a nonempty register by one idle bit at
the specified position. We distinguish the last two positions. A
hypothesis at one position does not imply availability at the other. -/
def A14 (n : ℕ) (p : IdlePlacement.Position) : Prop :=
  IdlePlacement.At T O n p

/-- Append the idle bit at the end of the register. -/
def AppendIdle : Prop := ∀ n, A14 T O n .last

/-- Both orderings at width two. No hypothesis on larger systems. -/
def IdlePair : Prop := ∀ p, A14 T O 0 p

/-- Apply the same one-bit extension rule in both orderings at each step. -/
def IdleSlots : Prop := ∀ n p, A14 T O n p

/-- Use both positions on a pair and append only at larger widths. -/
def IdleExtensions : Prop := AppendIdle T O ∧ LocalTableActions.RightIdle T O

theorem IdleSlots.append (h : IdleSlots T O) : AppendIdle T O := fun n => h n .last

/-- The action on the second bit follows by reading the two tensor
factors in the opposite order. No physical swap gate is required. -/
theorem IdlePair.second (h : IdlePair T O) : LocalTableActions.RightIdle T O :=
  (IdlePlacement.previous_iff T O).mp (h .previous)

theorem IdleSlots.extensions (h : IdleSlots T O) : IdleExtensions T O :=
  ⟨h.append T O,IdlePair.second T O (h 0)⟩

end Registers

/-! ## Removing an outcome · A15–A19 -/

section Omission
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)

/-- A15. Distinct small preparations remain distinguishable. -/
def A15 : Prop := InjOn j L.states

/-- A16. Every state of the zero-outcome face is represented. -/
def A16 : Prop := ⇑j '' L.states = {x ∈ R.states | p x = 0}

/-- Faithfulness and exact image use the same embedding. -/
def OmissionFace : Prop := A15 L j ∧ A16 L R p j

/-- A17. Restrict tests to the smaller system. -/
def A17 : Prop :=
  ∀ f ∈ R.effects, ∃ g ∈ L.effects, ∀ x ∈ L.states, f (j x) = g x

/-- A18. Extend allowed transformations. -/
def A18 : Prop :=
  ∀ g ∈ L.changes, ∃ f ∈ R.changes, ∀ x ∈ L.states, f (j x) = j (g x)

/-- A19. Restrict transformations taking the face onto itself. -/
def A19 : Prop :=
  ∀ f ∈ R.changes, ⇑f '' (⇑j '' L.states) = ⇑j '' L.states →
    ∃ g ∈ L.changes, ∀ x ∈ L.states, f (j x) = j (g x)

end Omission

section SuccessiveOmissions
variable {F : ℕ → StateCount.System} (O : Family F)

/-- A finite sequence of one-outcome omissions using the given devices.
Each step has both the face property and the extension property. -/
inductive A19.Chain (O : Family F) (n : ℕ) : ∀ m, ((F n).Space →ₗ[ℝ] (F m).Space) → Prop where
  | start : A19.Chain O n n LinearMap.id
  | step {m : ℕ} {i : (F n).Space →ₗ[ℝ] (F m).Space}
      {j : (F m).Space →ₗ[ℝ] (F (m+1)).Space} {p : Module.Dual ℝ (F (m+1)).Space} :
      A19.Chain O n m i → OmissionFace (O m) (O (m+1)) p j → A18 (O m) (O (m+1)) j →
        A19.Chain O n (m+1) (j ∘ₗ i)

/-- A19, finite omissions. Preserving the final face is sufficient.
An intermediate face need not be invariant under the change. -/
def A19.finite : Prop :=
  ∀ n, 1 ≤ n → ∀ m j, A19.Chain O n m j → A19 (O n) (O m) j

end SuccessiveOmissions

/-! ## Spacetime and clocks · A20–A23 -/

section Spacetime
variable {Frame Protocol Outcome Link : Type*}

/-- A20. Labels identify the same local protocol and event in different
local inertial frames, with apparatus and outcomes transformed together. -/
def A20 (prob : Frame → Protocol → Outcome → ℝ) : Prop :=
  ∀ i j t e, prob i t e = prob j t e

/-- A21. Link ranges over actual controlled influences. The elapsed time `dt` along a link is signed. -/
def A21 (dt : Frame → Link → ℝ) : Prop := ∀ i l, 0 ≤ dt i l

/-- A22. The speed is common to all links and frames. Use the absolute
time difference here so that A22 does not encode A21. -/
def A22 (dt : Frame → Link → ℝ) (dist : Frame → Link → ℝ≥0) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i l, (dist i l : ℝ) ≤ c * |dt i l|

/-- A23. Each specified scalar clock reading from a fixed origin
is Borel measurable. The finite spanning probes in the reconstruction
are obtained from the state and test spaces. -/
def A23 (reading : ℝ → ℝ) : Prop := Measurable reading

/-- A23 for the available preparations and tests of a finite system. -/
def A23.readings {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
    (evolve : ℝ → Module.End ℝ V) : Prop :=
  ∀ x ∈ O.states, ∀ e ∈ O.effects, A23 (fun t => e (evolve t x))

end Spacetime

/-! ## Energy · A24–A25 -/

section Energy
variable {Generator : Type*}

/-- A24. Generator ranges over defined physical time-translation generators.
Each spectrum can have its own lower bound. -/
def A24 (spectrum : Generator → Set ℝ) : Prop :=
  ∀ g, BddBelow (spectrum g)

/-- A25. For each measured sample one fixed generator allows arbitrarily
many copies, up to any prescribed excess energy per copy. The preparation
relation specifies which total energies are actually achievable. -/
def A25 {G : Type*} (s : G → Set ℝ) (vac : ℝ) (samples : Set ℝ)
    (prepared : ℝ → ℕ → ℝ → Prop) : Prop :=
  ∀ x ∈ samples, ∃ g : G, ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, N ≤ n ∧ ∃ e ∈ s g, prepared x n e ∧ e ≤ vac + n * (x + ε)

end Energy

end
end Theory.Axioms
