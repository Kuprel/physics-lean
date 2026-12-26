import math.FiniteRecords
import physics.IdleEquivalence

namespace Theory
noncomputable section
open StateCount Laboratory Reconstruction QuantumTheory ManyTables ManyBitPauli
open CompleteReadouts Axioms
open scoped TensorProduct

namespace FiniteRecords
open Set PairTables ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone
open QubitFromModel PairFromModel Products
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System} {T : Laboratory.Tomography F} {L : Labs T} (D : Dynamics L)

theorem grouped (a3 : ∀ k, 1 ≤ k → ∀ Q : CompleteReadouts.Complete ((observed D) k) k,
      Axioms.A3 ((observed D) k) Q.readings) (n : ℕ)
    (Q : Complete (observed D (size n)) (size n)) :
    A3 (observed D (size n)) (MeasuredRegisters.recording D n Q) := by
  intro p hp
  obtain ⟨e,he,read⟩ := a3 _ (Nat.one_le_pow _ _ (by decide)) Q
    (p ∘ (number n).symm) (fun i => hp _)
  refine ⟨e,he,fun x hx => ?_⟩
  rw [read x hx,← (number n).sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,MeasuredRegisters.outcome,
    CompleteReadouts.Complete.diagonal_re]

local notation "T₀" => Laboratory.tables L
local notation "O₀" => observed D

variable (X : Complete (observed D 2) 2) (b : Sites F)
    (read : ∀ k i x, X.p i x = ((b k x).val i i).re)
    (available : JointOutcomes.Available D)

include read available in
/-- Only single cells of A3 are needed to realize each word. -/
theorem test (n : ℕ) (i : Fin (size n)) : diagonal L b n i ∈ (O₀ (size n)).effects := by
  induction n with
  | zero =>
    have eq : diagonal L b 0 i = X.p i := LinearMap.ext (first D X b read i)
    exact eq.symm ▸ X.test i
  | succ n ih =>
    obtain ⟨⟨a,c⟩,rfl⟩ := (@finProdFinEquiv (size n) 2).surjective i
    obtain ⟨_,record⟩ := available (size n) (Nat.one_le_pow _ _ (by decide))
    obtain ⟨p,hp,value⟩ := record _ (ih a) _ (X.test c)
      (fun k => if k = (true,true) then 1 else 0) (by intro; split <;> simp)
    have eq : diagonal L b (n+1) (finProdFinEquiv (a,c)) = p := by
      apply LinearMap.ext_on (WeightedReachability.base_spans (L.tests (size n * 2)).weight)
      intro z hz
      refine (step D X b read n a c z).trans ?_
      rw [value z hz]
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact (JointOutcomes.diagonal L _ _ _ _ z (true,true)).symm
    rw [eq]
    exact hp

open Matrix PairGates KadisonWigner
open scoped ComplexOrder

include read available in
/-- The coordinate questions are individual strings, without arbitrary
grouping of a complete measurement. -/
theorem singles (n : ℕ) : MeasurementMixtures.Singles (observed D) (size n) (matrix T₀ b n) := by
  intro i
  refine ⟨_,test D X b read available n (number n i),fun z _ => ?_⟩
  unfold FiniteRecords.diagonal
  rw [Equiv.symm_apply_apply]
  rfl

include read available in
/-- A single binary-table cell reads the last bit without retaining
the earlier outcomes. -/
theorem last_test (n : ℕ) :
    ∃ f ∈ (observed D (size (n+1))).effects, ∀ z ∈ (observed D (size (n+1))).states,
      f z = (LevelFace.block (port n 0) (matrix T₀ b (n+1) z)).trace.re := by
  have hn : 1 ≤ size n := Nat.one_le_pow _ _ (by decide)
  obtain ⟨u,record⟩ := available (size n) hn
  obtain ⟨p,hp,value⟩ := record _ u.left _ (X.test 0)
    (fun k => if k = (true,true) then 1 else 0) (by intro; split <;> simp)
  refine ⟨p,hp,fun z hz => ?_⟩
  refine (value _ hz).trans ?_
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact (JointOutcomes.diagonal L _ _ _ _ z (true,true)).trans
    (block_trace D X b read (fun k => (available (size k) (Nat.one_le_pow _ _ (by decide))).1)
      n 0 z).symm

include read available in
/-- Reconstruct all bounded tests by programming one final binary
detector. Neither mixing nor grouping arbitrary complete readouts is an
input to the construction. -/
theorem by_detector
    (h0 : ∀ i, ∃ x ∈ (F 2).cone, (b i x).val = basisP (0 : Fin 2))
    (faces : MeasurementMixtures.Faces (observed D))
    (n : ℕ) (a2 : A2 (observed D (size (n+1))))
    (axes : IdlePlacement.Coherent b) (idle : WiderIdle T₀ O₀)
    (base : LocalExperiments.PurePairUse T₀ b 1 (O₀ 4))
    (N : ℕ) (hN : 1 ≤ N) (capacity : N ≤ size n) :
    MeasurementMixtures.Charted (observed D) N := by
  let copy := Fin.castLEEmb capacity
  obtain ⟨states,gates⟩ := OperationalRegisters.gates_of_readings D X read
    (fun k => (available (size k) (Nat.one_le_pow _ _ (by decide))).1) h0 axes idle base
    (n+1) (by omega)
  have bound : N < size (n+1) := by
    change N < size n * 2
    omega
  exact MeasurementMixtures.charted_by_detector (observed D) faces hN bound
    (L.tests N).weight rfl (number (n+1)) (singles D X b read available _)
    a2 ⟨fun _ hx => states.subset ⟨_,hx,rfl⟩,
      (matrix_injective T₀ b _).injOn,states.symm.subset⟩ gates
    (port n 0) (port n 1) (separate n) copy (last_test D X b read available n)

include read available in
/-- With calibrated axes, only outcome grouping and the register action
remain. This construction works for every orientation and pair group. -/
theorem ports_of_readings (G : PairFromModel.Changes) (J : PairWigner.Chart)
    (a3 : ∀ k, 1 ≤ k → ∀ Q : CompleteReadouts.Complete (O₀ k) k, Axioms.A3 (O₀ k) Q.readings)
    (action : IdlePlacement.PairAccess T₀ O₀ b G J) : MeasuredRegisters.Ports D b G J := by
  have all (n : ℕ) := (register_iff D X b read
    (fun k => (available (size k) (Nat.one_le_pow _ _ (by decide))).1) n).mpr
      (test D X b read available n)
  choose Q hQ using all
  exact ⟨action,Q,fun n _ => ⟨grouped D a3 n (Q n),fun _ j => hQ n j _⟩⟩

variable {G H : Type*} [Group G] [Group H] (s : Apparatus F G H)
  (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates s.model K)
  (J : PairWigner.Chart)

local notation "B" => SiteAxes.sites s.m.reduction.chart (And.right s.m.reduction.shape) K J

/-- A2 need only hold on registers of unbounded capacity. -/
def LargeBefore (O : Family F) : Prop :=
  ∀ N, ∃ n, N ≤ size n ∧ A2 (O (size (n+1)))

theorem large_before {O : Family F} (a2 : ∀ n, 1 ≤ n → A2 (O (size n))) : LargeBefore O :=
  fun N => ⟨N,N.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ N)),
    a2 _ (by omega)⟩

/-- Once the pair chart is fixed, all bounded linear tests follow by
using a large enough register and reading its last bit. -/
theorem all_tests
    (motion : ∀ K, Coordinates s.model K → PairOperators.FromPole (s.model.states K)
      (s.model.changes K))
    (idle : WiderIdle (tables s.m.L) (observed s.m.D))
    (before : LargeBefore (observed s.m.D)) :
    ∀ N, 1 ≤ N → MeasurementMixtures.Charted (observed s.m.D) N := by
  let inv := ObservableReconstruction.invariant s.ρ s.stable
  let _ := ObservableControls.compact s.ρ inv s.m.reduction.shape s.a10
  let _ := ObservableControls.topological_group s.ρ inv s.m.reduction.shape
  obtain ⟨k,K,hk⟩ := model_meets_pair_hypotheses s.model
  have dim : k = 2 := Nat.succ.inj (hk.three SphereRecovery.turns_from_transitivity)
  subst k
  obtain ⟨J,ho,_,hd⟩ := OperationalRegisters.universal_chart s.model hk (s.extend K hk)
    (PairOperators.paths s.model hk (motion K hk))
  have local_eq := local_read s.m.D _ s.m.reduction.chart s.m.calibrated s.model.shared s.measured K
    hk.ball hk.pole_eq s.m.reduction.shape.2 J
  have hz := RegisterModel.zero_site hk.ball
    (SiteAxes.aligned s.m.reduction.chart s.m.reduction.shape.2 K J)
  have axes := PairCoordinates.coherent s.m.reduction.chart s.m.reduction.shape.2 K J
  have base := PairCoordinates.base s.m.reduction.chart s.m.reduction.shape.2 K J
    (tables s.m.L) s.action ho (O := observed s.m.D 4)
    (fun g => (s.physical _).mpr ⟨g,fun _ => rfl⟩)
  intro N hn
  obtain ⟨n,cap,a2⟩ := before N
  exact by_detector s.m.D _ _ local_eq s.outcomes hz
    (TestExtension.faces _ s.rem) n a2 axes idle (base.pure_pairs hd) N hn cap

include hk in
/-- Every grouping used by these ports is derived from the chart. -/
theorem ports (all : ∀ N, 1 ≤ N → MeasurementMixtures.Charted (observed s.m.D) N)
    (action : IdlePlacement.PairAccess (tables s.m.L) (observed s.m.D) B (s.model.changes K) J) :
    MeasuredRegisters.Ports s.m.D B (s.model.changes K) J := by
  have local_eq := local_read s.m.D _ s.m.reduction.chart s.m.calibrated s.model.shared s.measured K
    hk.ball hk.pole_eq s.m.reduction.shape.2 J
  refine ports_of_readings s.m.D _ B local_eq s.outcomes _ J ?_ action
  intro N hn Q
  obtain ⟨_,_,full⟩ := all N hn
  exact A3.complete_of_full full Q
end FiniteRecords
end
end Theory

namespace Theory.Reconstruction
noncomputable section
open StateCount Laboratory PairTables QubitFromModel ThreeDimensions OperationalProperties
open PairFromModel QuantumTheory ManyTables Axioms
open scoped Matrix.Norms.Elementwise

universe u
variable {F : ℕ → System} {G H : Type*} [Group G] [Group H]

/-- Pair actions and access to a sequence of large registers.
All bounded tests and the complete recorded ports are consequences. -/
structure Experiments (F : ℕ → System) (G H : Type*) [Group G] [Group H]
    extends Apparatus.{u} F G H where
  before : FiniteRecords.LargeBefore (observed m.D)
  pairMotion : ∀ K, Coordinates toApparatus.model K →
    PairOperators.FromPole (toApparatus.model.states K) (toApparatus.model.changes K)
  wider : WiderIdle (tables m.L) (observed m.D)

variable (E : Experiments F G H)

theorem Experiments.slots : IdleSlots (tables E.m.L) (observed E.m.D) :=
  idle_slots_iff.mpr ⟨E.idle,E.wider⟩

/-- The group used to select the chart is the actual group of pair
devices. There is no separate register-access field. -/
theorem Experiments.on_register (K : E.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ))
    (hk : Coordinates E.model K) (J : PairWigner.Chart) (ho : PairGates.Orientation J)
    (hj : ⇑J '' E.model.states K = TwoBits.qubitPairs) :
    IdlePlacement.PairAccess (tables E.m.L) (observed E.m.D)
      (SiteAxes.sites E.m.reduction.chart E.m.reduction.shape.2 K J) (E.model.changes K) J :=
  E.toApparatus.routed E.wider K hk J ho hj

theorem Experiments.charted :
    ∀ N, 1 ≤ N → MeasurementMixtures.Charted (observed E.m.D) N :=
  FiniteRecords.all_tests E.toApparatus E.pairMotion E.wider E.before

/-- A2 then holds at every positive size, including one bit. -/
theorem Experiments.before_test (N : ℕ) (hn : 1 ≤ N) : A2 (observed E.m.D N) := by
  obtain ⟨_,_,full⟩ := E.charted N hn
  exact A2.of_full full

theorem Experiments.paths (K : E.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates E.model K) :
    QuantumLinks.PairPaths (E.model.states K) (E.model.changes K) :=
  PairOperators.paths E.model hk (E.pairMotion K hk)

/-- Exact tests and their compact set of readings are conclusions at
every positive level, including the bit itself. -/
theorem reconstructed_readings :
    Module.finrank ℝ E.m.Space = 3 ∧ ∀ N, 1 ≤ N →
      Reconstructed (observed E.m.D) N ∧ TestLimits (observed E.m.D N) ∧
      BitTestLimits.ClosedTests (observed E.m.D N) ∧ measurement_mixtures (observed E.m.D N) ∧
      IsCompact (LaboratoryCalibration.readings (observed E.m.D N) '' (observed E.m.D N).effects) := by
  refine ReadoutReconstruction.all_levels E.m.D E.ρ E.m.reduction.chart E.m.reduction.shape
    E.stable E.action E.a11 E.a6 E.m.calibrated E.rem
    (E.m.bit E.a6) E.append E.joint
    (PairRecords.products E.m.D _ E.joint.toCoupling E.comparePair)
    E.locality E.a10 (fun _ _ => E.before_test _ (Nat.one_le_pow _ _ (by decide)))
    E.extend E.paths ?_ (E.slots.append _ _)
  intro K hk J ho hj
  exact MeasuredRegisters.records E.m.D _ hk.ball
    (SiteAxes.aligned E.m.reduction.chart E.m.reduction.shape.2 K J)
    (FiniteRecords.ports E.toApparatus K hk J E.charted (E.on_register K hk J ho hj))

/-- Public reconstruction from the finite measurements and remaining
laboratory conditions. There is no topology on the original device names. -/
theorem quantum_theory :
    Module.finrank ℝ E.m.Space = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed E.m.D) N := by
  obtain ⟨dim,levels⟩ := reconstructed_readings E
  exact ⟨dim,fun N hn => (levels N hn).1⟩
end
end Theory.Reconstruction
