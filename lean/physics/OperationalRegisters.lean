import math.OperationalRegisters
import math.FiniteRecords
import physics.OperationalConsequences

namespace Theory.OperationalRegisters
open Matrix StateCount ThreeDimensions Turns TwoBits PairTables PairFromModel
open QubitFromModel PairGates PairWigner ManyTables ManyBitPauli QuantumTheory
open ModelOperations ManyBits StateAutomorphisms KadisonWigner RegisterModel
open LocalExperiments
open scoped ComplexOrder
noncomputable section

variable {F : ℕ → System} {T : Tables F} {b : Sites F}
  {D : Changes} {J : Chart} {O : Family F}

/-- Operational meaning of a register in the two calibrated port conventions.
The matrix encodes the readings linearly. It need not yet be positive. -/
structure Devices (T : Tables F) (b : Sites F) (D : Changes) (J : Chart) (O : Family F) :
    Prop where
  states : ∀ n, 1 ≤ n → (O (size n)).states = preparations T b n
  read : ∀ n, 1 ≤ n → Axioms.A3 (O (size n)) (matrix T b n)
  circuits : ∀ n, 1 ≤ n → Convex ℝ (O (size n)).effects ∧ Axioms.A2 (O (size n))
  pair : Axioms.A16 T O b D J
  idle : Axioms.A14 T O

/-- States and gates use only preparations, recorded outcomes and pair
access. The test and idle-bit hypotheses enter later, in registers. -/
theorem states_and_gates (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (states : ∀ n, 1 ≤ n → (O (size n)).states = preparations T b n)
    (read : ∀ n, 1 ≤ n → Axioms.A3 (O (size n)) (matrix T b n))
    (pair : Axioms.A16 T O b D J) (n : ℕ) (hn : 1 ≤ n) :
    ⇑(matrix T b n) '' (O (size n)).states = densities (Bits (n+1)) ∧
    AllGates (densities (Bits (n+1))) (changes (O (size n)) (matrix T b n)) := by
  exact universal (O := O) hd h0 hn (states n hn)
    (fun x hx => Readout.nonneg _ _ (read n hn) x hx _) (pair n hn)

section Calibrated
open Laboratory Reconstruction CompleteReadouts

/-- In a calibrated tensor system one-bit tests already give positivity
for the zero word. No collective register test is needed to determine the
state space or to implement all unitary gates. -/
theorem gates_of_readings {T : Tomography F} {L : Labs T} (A : Dynamics L)
    (X : Complete (observed A 2) 2)
    (read : ∀ k i x, X.p i x = ((b k x).val i i).re)
    (unit : ∀ n, LaboratoryPairs.Units L (show 1 ≤ size n from Nat.one_le_pow _ _ (by decide))
      (show 1 ≤ 2 by decide))
    (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (pair : Axioms.A16 (tables L) (observed A) b D J) (n : ℕ) (hn : 1 ≤ n) :
    ⇑(matrix (tables L) b n) '' (observed A (size n)).states = densities (Bits (n+1)) ∧
    AllGates (densities (Bits (n+1))) (changes (observed A (size n)) (matrix (tables L) b n)) :=
  universal (O := observed A) hd h0 hn (FiniteRecords.states A X b read unit n)
    (fun x hx => FiniteRecords.diagonal_nonneg A X b read n x hx _) (pair n hn)
end Calibrated

theorem registers (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (h : Devices T b D J O) (n : ℕ) (hn : 1 ≤ n) :
    Identifies (O (size n)) (matrix T b n) := by
  obtain ⟨hs,hall⟩ := states_and_gates hd h0 h.states h.read h.pair n hn
  have he := (states_and_gates hd h0 h.states h.read h.pair (n+1) (by omega)).1
  have hg := Spectator.exact_group hs he hall (h.idle n)
  have hi := matrix_injective T b n
  exact identifies _ _ hi hs hg (exact_effects _ _ hi hs hall
    (Readout.processing _ _ (h.read n hn) ⟨(h.circuits n hn).1,(h.circuits n hn).2⟩))

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (M : Model ρ S F H) (O : Family F)

/-- A laboratory connects the same pair of ports at all sizes. The
choice between the two chart conventions is made by the pair theorem. -/
def Wiring (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) : Prop :=
  ∀ J, Orientation J → ⇑J '' M.states K = qubitPairs →
    Devices M.tables (SiteAxes.sites M.chart M.inside K J) (M.changes K) J O

theorem from_pair {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)
    (he : SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (hp : QuantumLinks.PairPaths (M.states K) (M.changes K))
    (hw : Wiring M O K) :
    ∃ b : Sites F, ∀ n, 1 ≤ n → Identifies (O (size n)) (matrix M.tables b n) := by
  obtain ⟨J,ho,hj,hd⟩ := universal_chart M hk he hp
  exact ⟨_,registers hd (zero_site hk.ball (SiteAxes.aligned M.chart M.inside K J))
    (hw J ho hj)⟩
end
end Theory.OperationalRegisters
