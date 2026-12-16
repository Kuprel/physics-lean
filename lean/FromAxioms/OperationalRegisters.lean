import FromAxioms.SourceNode
import FromAxioms.StarGates
import FromAxioms.LocalExperiments
import FromAxioms.SiteAxes
import FromAxioms.Spectator
import FromAxioms.Readout
import FromAxioms.QuantumLinks

/-!
# Register reconstruction using only the first port of the pair device

There is no input identifying quantum states, admissible gates, or all
allowed effects on any register. The independent device rules concern
only the same pair connected to a chosen second site and a device with
one unused bit. The readout is the list of ordinary bit outcomes.
-/
namespace FromAxioms.OperationalRegisters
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
  read : ∀ n, 1 ≤ n → Readout.Record (O (size n)) (matrix T b n)
  circuits : ∀ n, 1 ≤ n → Readout.Circuits (O (size n))
  pair : ∀ n, 1 ≤ n → LocalUse T b n D J (O (size n))
  idle : ∀ n, 1 ≤ n → Spectator.Idle T n (O (size n)) (O (size (n+1)))

/-- States and gates use only preparations, recorded outcomes and pair
access. The test and idle-bit hypotheses enter later, in registers. -/
theorem states_and_gates (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (states : ∀ n, 1 ≤ n → (O (size n)).states = preparations T b n)
    (read : ∀ n, 1 ≤ n → SourceNode.A6 (O (size n)) (matrix T b n))
    (pair : SourceNode.A14 T O b D J) (n : ℕ) (hn : 1 ≤ n) :
    ⇑(matrix T b n) '' (O (size n)).states = densities (Bits (n+1)) ∧
    AllGates (densities (Bits (n+1))) (changes (O (size n)) (matrix T b n)) := by
  let C := matrix T b n
  let R := O (size n)
  have hg := laws R C (matrix_injective T b n)
  have hl := StarGates.all_pairs hg 0 (first_gates (pair n hn) hd)
  have hcv : Convex ℝ R.states := (states n hn).symm ▸ convex_preparations T b n
  have hh : ∀ A ∈ ⇑C '' R.states, A.IsHermitian ∧ A.trace = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨matrix_hermitian T b x,trace_one T b ((states n hn) ▸ hx)⟩
  have hp : ∀ A ∈ ⇑C '' R.states, 0 ≤ (A * basisP (0 : Bits (n+1))).trace.re := by
    rintro _ ⟨x,hx,rfl⟩
    rw [trace_mul_comm,basisP_eq,trace_single_mul,one_smul]
    exact Readout.nonneg _ _ (read n hn) x hx _
  have hz : basisP (0 : Bits (n+1)) ∈ ⇑C '' R.states := by
    change _ ∈ ⇑C '' (O (size n)).states
    rw [states n hn]
    exact zero_prepared T b n h0
  obtain ⟨hs,ha⟩ := manyBits_states_eq (by omega) hg hl (hcv.linear_image C) hh hz hp
  rw [hs] at ha
  exact ⟨hs,ha⟩

theorem registers (hd : ∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J)
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (h : Devices T b D J O) (n : ℕ) (hn : 1 ≤ n) :
    Identifies (O (size n)) (matrix T b n) := by
  obtain ⟨hs,hall⟩ := states_and_gates hd h0 h.states h.read h.pair n hn
  have he := (states_and_gates hd h0 h.states h.read h.pair (n+1) (by omega)).1
  have hg := Spectator.exact_group hs he hall (h.idle n hn)
  have hi := matrix_injective T b n
  exact identifies _ _ hi hs hg (exact_effects _ _ hi hs hall
    (Readout.processing _ _ (h.read n hn) (h.circuits n hn)))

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
  have hn := weight_nonneg_of_products hk.products
  have hr := QuantumLinks.reaches_of_paths hp hn hk.prepared
  obtain ⟨J,ho,hj⟩ := choose_chart (pair_of_coordinates M hk he hr)
  have hs := SphereThree.rotationsThree_subset hk.group
  have hl : LocalRotations (M.changes K) :=
    fun A hA B hB => hk.local_mem A (hs hA) B (hs hB)
  have hg : ∀ T ∈ M.changes K, T '' M.states K = M.states K :=
    fun _ hT => pairGroup_preserves _ _ K M.inside M.action hT
  have hsc : PairLength.SwapAndCnot (linearMaps (M.changes K)) := by
    refine SwapCnot.swapAndCnot_of_extension hn hk.prepared ?_ ?_ he
    · rintro g ⟨T,hT,ht⟩
      rw [← ht]
      exact hg T hT
    · intro A hA B hB
      obtain ⟨T,hT,ht⟩ := hl A hA B hB
      exact ⟨T,hT,funext ht⟩
  have hd := fun (U : Mat) (hu : Uᴴ * U = 1) => unitary_mem ho hj hl hg hsc hu
  exact ⟨_,registers hd (zero_site hk.ball (SiteAxes.aligned M.chart M.inside K J))
    (hw J ho hj)⟩

end
end FromAxioms.OperationalRegisters
