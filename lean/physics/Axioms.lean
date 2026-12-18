import math.ControlSettings
import math.ControlComposition

/-!
# Core physical premises

These predicates describe preparations, tests, controls, inertial records,
clocks, energy and static forces. Thematic files ending in `Axioms.lean`
give the more specific experimental predicates. See `../results.tsv` for
the complete numbering. Each premise is an explicit argument when used.

Composition is a theorem of the operations model in `math.ControlComposition`.
The inverse result in finite reconstruction uses closure of the controls
on the same system.
-/

namespace Theory.Axioms
open Theory ModelOperations QuantumTheory OperationalProperties StaticExperiments
open Set Filter Topology
open scoped NNReal
noncomputable section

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

section JointMeasurements
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)

/-- A9. Any specified local states occur together as marginals. -/
def A9 : Prop := ∀ s b, ∃ z, E.left z = s ∧ E.right z = b

/-- A10. A single conditional state reproduces the entire row of joint tests
for a specified event of positive probability. -/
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

/-- A14. A register with at least one bit can be extended by an idle
bit. Here `size n` is the size of an `n + 1` bit register. -/
def A14 : Prop :=
  ∀ n, ∀ g ∈ (O (size n)).changes,
    ∃ f ∈ (O (size (n+1))).changes, ∀ z,
      (lastTable T n).table (f z) =
        TensorProduct.map g LinearMap.id ((lastTable T n).table z)

/-- A15, the other port. A change on the second bit can leave the first idle. -/
def A15 : Prop :=
  ∀ h ∈ (O 2).changes, ∃ f ∈ (O 4).changes, ∀ z,
    (lastTable T 0).table (f z) =
      TensorProduct.map LinearMap.id h ((lastTable T 0).table z)

/-- IdleExtensions. Both placements of the idle bit on a pair are permitted. -/
def IdleExtensions : Prop := A14 T O ∧ A15 T O

/-- A16. Couple the designated bit to each other site, with the remaining
sites acting as spectators on product preparations. -/
def A16 (b : Sites F) (D : PairFromModel.Changes) (J : PairWigner.Chart) : Prop :=
  ∀ n, 1 ≤ n → ∀ j : Fin (n+1), ∀ h : 0 ≠ j, ∀ R ∈ D,
    ∃ g ∈ (O (size n)).changes,
      ∀ a : Fin (n+1) → BitMat, (∀ k, a k ∈ densities (Fin 2)) →
      ∀ B ∈ densities Index, R (point J (a 0 ⊗ₖ a j)) = point J B →
      ∀ x, matrix T b n x = piKron a →
        matrix T b n (g x) = place h (LocalExperiments.others 0 j a) B

end Registers

section Omission
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : Operations V) (R : Operations W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)

/-- A17. Distinct small preparations remain distinguishable. -/
def A17 : Prop := InjOn j L.states

/-- A18. Every state of the zero-outcome face is represented. -/
def A18 : Prop := ⇑j '' L.states = {x ∈ R.states | p x = 0}

/-- Faithfulness and exact image use the same embedding. -/
def OmissionFace : Prop := A17 L j ∧ A18 L R p j

/-- A19. Restrict tests to the smaller system. -/
def A19 : Prop :=
  ∀ f ∈ R.effects, ∃ g ∈ L.effects, ∀ x ∈ L.states, f (j x) = g x

/-- A20. Extend allowed transformations. -/
def A20 : Prop :=
  ∀ g ∈ L.changes, ∃ f ∈ R.changes, ∀ x ∈ L.states, f (j x) = j (g x)

/-- A21. Restrict transformations taking the face onto itself. -/
def A21 : Prop :=
  ∀ f ∈ R.changes, ⇑f '' (⇑j '' L.states) = ⇑j '' L.states →
    ∃ g ∈ L.changes, ∀ x ∈ L.states, f (j x) = j (g x)

end Omission

section SuccessiveOmissions
variable {F : ℕ → StateCount.System} (O : Family F)

/-- A finite sequence of one-outcome omissions using the given devices.
Each step has both the face property and the extension property. -/
inductive A21.Chain (O : Family F) (n : ℕ) : ∀ m, ((F n).Space →ₗ[ℝ] (F m).Space) → Prop where
  | start : A21.Chain O n n LinearMap.id
  | step {m : ℕ} {i : (F n).Space →ₗ[ℝ] (F m).Space}
      {j : (F m).Space →ₗ[ℝ] (F (m+1)).Space} {p : Module.Dual ℝ (F (m+1)).Space} :
      A21.Chain O n m i → OmissionFace (O m) (O (m+1)) p j → A20 (O m) (O (m+1)) j →
        A21.Chain O n (m+1) (j ∘ₗ i)

/-- A21, finite omissions. Preserving the final face is sufficient.
An intermediate face need not be invariant under the change. -/
def A21.finite : Prop :=
  ∀ n, 1 ≤ n → ∀ m j, A21.Chain O n m j → A21 (O n) (O m) j

end SuccessiveOmissions

section LocalPhysics
variable {Frame Protocol Outcome Link Generator : Type*}

/-- A22. Labels identify the same local protocol and event in different
local inertial frames, with apparatus and outcomes transformed together. -/
def A22 (prob : Frame → Protocol → Outcome → ℝ) : Prop :=
  ∀ i j t e, prob i t e = prob j t e

/-- A23. Link ranges over actual controlled influences. The elapsed time is signed. -/
def A23 (dt : Frame → Link → ℝ) : Prop := ∀ i l, 0 ≤ dt i l

/-- A24. The speed is common to all links and frames. Use the absolute
time difference here so that A24 does not encode A23. -/
def A24 (dt : Frame → Link → ℝ) (dist : Frame → Link → ℝ≥0) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i l, (dist i l : ℝ) ≤ c * |dt i l|

/-- A25. Each specified scalar clock reading from a fixed origin
is Borel measurable. The finite spanning probes in the reconstruction
are obtained from the state and test spaces. -/
def A25 (reading : ℝ → ℝ) : Prop := Measurable reading

/-- A25 for the available preparations and tests of a finite system. -/
def A25.readings {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
    (evolve : ℝ → Module.End ℝ V) : Prop :=
  ∀ x ∈ O.states, ∀ e ∈ O.effects, A25 (fun t => e (evolve t x))

/-- A26. Generator ranges over defined physical time-translation generators.
Each spectrum can have its own lower bound. -/
def A26 (spectrum : Generator → Set ℝ) : Prop :=
  ∀ g, BddBelow (spectrum g)

/-- A27. For each measured sample one fixed generator allows arbitrarily
many copies, up to any prescribed excess energy per copy. The preparation
relation specifies which total energies are actually achievable. -/
def A27 {G : Type*} (s : G → Set ℝ) (vac : ℝ) (samples : Set ℝ)
    (prepared : ℝ → ℕ → ℝ → Prop) : Prop :=
  ∀ x ∈ samples, ∃ g : G, ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, N ≤ n ∧ ∃ e ∈ s g, prepared x n e ∧ e ≤ vac + n * (x + ε)

end LocalPhysics

section Gravity
variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

/-- A28. Nonnegative inward acceleration for the fixed neutral pair. -/
def A28 : Prop := ∀ r > clearance T, 0 ≤ T.bare T.pair r

/-- A29. Decay at infinite separation. -/
def A29 : Prop := Tendsto (T.bare T.pair) atTop (𝓝 0)

/-- A30. A nonzero inverse-power lower bound in magnitude for all large
separations. No specific exponent or asymptotic coefficient is assumed. -/
def A30 : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧
    ∀ r > R, c ≤ r ^ n * |T.bare T.pair r|

/-- A31. One lower fraction for every admissible shield and separation.
The product form also makes sense when the bare signal is zero. -/
def A31 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ b, ∀ r > clearance T, T.admissible T.pair b r →
    η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * T.screened T.pair b r

end Gravity

end
end Theory.Axioms
