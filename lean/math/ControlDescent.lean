import math.MatrixInclusions

/-!
# Propagation of control groups between capacities

One restriction map at each adjacent pair of dimensions suffices.
A large supply of unitary gates propagates downwards. In their presence
any extra symmetry propagates downwards too. With extensions in the
other direction the choice of symmetry group is uniform.
-/
namespace Theory.ControlDescent
noncomputable section
open QuantumOperations QuantumCone RegisterExtension RegisterLocality ModelOperations
open MatrixInclusions MatrixSymmetries ManyTables QuantumExample QuantumSystems
open QuantumPairExample LocalExperiments LocalTableActions

variable (O : QuantumTheory.Family quantumSystem)

def DensityStates : Prop := ∀ k, 1 ≤ k → (O k).states = (family k).states

def Restrictions : Prop :=
  ∀ k, 1 ≤ k → ∃ j, Inclusion j ∧ Restricts (O k) (O (k+1)) j

def Extensions : Prop :=
  ∀ k, 1 ≤ k → ∃ j, Inclusion j ∧ Extends (O k) (O (k+1)) j

def AllTurns : Prop := ∀ k, 1 ≤ k → (family k).changes ≤ (O k).changes

def Exact : Prop := ∀ k, 1 ≤ k → (O k).changes = (family k).changes

def Maximal : Prop := ∀ k, 1 ≤ k → (O k).changes = (unrestricted k).changes

/-- Arbitrarily large registers, each tested only on pure products. -/
def CofinalPairs : Prop :=
  ∀ K, ∃ n, 1 ≤ n ∧ K ≤ size n ∧ PurePairUse model.tables sites n (O (size n))

variable {O}

theorem all_smaller (states : DensityStates O) (res : Restrictions O)
    {k n : ℕ} (hk : 1 ≤ k) (le : k ≤ n) (large : (family n).changes ≤ (O n).changes) :
    (family k).changes ≤ (O k).changes := by
  induction n, le using Nat.le_induction with
  | base => exact large
  | succ m hm ih =>
    apply ih
    obtain ⟨j,hj,restrict⟩ := res m (hk.trans hm)
    intro g hg
    obtain ⟨f,hf,e⟩ := hj.extend (Nat.le_succ m) g hg
    have face := face_onto (O := family m) ((family m).onto g hg) e
    rw [← states m (hk.trans hm)] at face
    obtain ⟨u,hu,r⟩ := restrict f (large hf) face
    rw [states m (hk.trans hm)] at r
    have eq : u = g := LinearMap.ext_on (states_span m) fun x hx =>
      hj.injective ((r x hx).symm.trans (e x hx))
    exact eq ▸ hu

theorem cofinal_iff (states : DensityStates O) (res : Restrictions O) :
    CofinalPairs O ↔ AllTurns O := by
  constructor
  · intro pair k hk
    obtain ⟨n,hn,le,pure⟩ := pair k
    exact all_smaller states res hk le (turns_of_pure hn (states _ (hk.trans le)) pure)
  · intro all k
    have hn : 1 ≤ k+1 := Nat.succ_pos _
    have le : k ≤ size (k+1) := (Nat.le_add_right k 2).trans (k+2).lt_two_pow_self.le
    have s : 1 ≤ size (k+1) := Nat.pow_pos (by decide)
    exact ⟨k+1,hn,le,((full_pair_iff hn (states _ s)).mpr (all _ s)).pure_pairs exact_pair.1⟩

/-- No extra change is possible upstairs if the lower system excludes
transpose. This assertion does not assume the extension rule. -/
theorem no_extra_above (states : DensityStates O) (res : Restrictions O) (all : AllTurns O)
    {k n : ℕ} (hk : 2 ≤ k) (le : k ≤ n) (small : (O k).changes ≤ (family k).changes) :
    (O n).changes = (family n).changes := by
  induction n, le using Nat.le_induction with
  | base => exact le_antisymm small (all k (by omega))
  | succ m hm ih =>
    rcases dichotomy (states (m+1) (by omega)) (all _ (by omega)) with h|h
    · exact h
    obtain ⟨j,hj,restrict⟩ := res m (by omega)
    let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact False.elim (transpose_not_turn _ (ih.le
      (hj.restrict_transpose (Nat.le_succ m) (states m (by omega)) h.ge restrict)))

theorem exact_iff_bit (states : DensityStates O) (res : Restrictions O) (all : AllTurns O) :
    Exact O ↔ (O 2).changes ≤ (family 2).changes := by
  refine ⟨fun h => (h 2 (by decide)).le,fun bit k hk => ?_⟩
  by_cases one : k = 1
  · subst k
    exact le_antisymm ((maximal (states 1 le_rfl)).trans one_level.le) (all _ hk)
  exact no_extra_above states res all le_rfl (by omega : 2 ≤ k) bit

/-- A single spectator test on the bit detects which of the two
possible bit orientations is permitted. -/
theorem exact_iff_first (states : DensityStates O) (res : Restrictions O)
    (pairs : CofinalPairs O) : Exact O ↔ First model.tables O := by
  have all := (cofinal_iff states res).mp pairs
  rw [exact_iff_bit states res all]
  refine ⟨fun small g hg => ?_,idle_only_turns (n := 0) (states 2 (by decide))
    (states 4 (by decide))⟩
  obtain ⟨f,hf,e⟩ := DeviceExample.idle 0 g (small hg)
  exact ⟨f,all 4 (by decide) hf,e⟩

/-- Extensions propagate the transpose upwards. No invariance of
intermediate subspaces is required. -/
theorem extra_above (states : DensityStates O) (ext : Extensions O) (all : AllTurns O)
    {k n : ℕ} (hk : 2 ≤ k) (le : k ≤ n) (small : transposeMap k ∈ (O k).changes) :
    (O n).changes = (unrestricted n).changes := by
  induction n, le using Nat.le_induction with
  | base => exact all_of_transpose (states k (by omega)) (all _ (by omega)) small
  | succ m hm ih =>
    rcases dichotomy (states (m+1) (by omega)) (all _ (by omega)) with h|h
    · obtain ⟨j,hj,extend⟩ := ext m (by omega)
      have ht := ih.ge (transpose_allowed m)
      obtain ⟨f,hf,e⟩ := extend _ ht
      rw [states m (by omega)] at e
      have face := face_onto (O := family m) (g := transposeMap m) (transpose_allowed m) e
      obtain ⟨g,hg,act⟩ := hj.restrict _ (h.le hf) face
      have eq : g = transposeMap m := LinearMap.ext_on (states_span m) fun x hx =>
        hj.injective ((act x hx).symm.trans (e x hx))
      let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact False.elim (transpose_not_turn _ (eq ▸ hg))
    · exact h

theorem uniform (states : DensityStates O) (res : Restrictions O)
    (ext : Extensions O) (all : AllTurns O) : Exact O ∨ Maximal O := by
  rcases dichotomy (states 2 (by decide)) (all _ (by decide)) with bit|bit
  · exact Or.inl ((exact_iff_bit states res all).mpr bit.le)
  right
  intro k hk
  by_cases one : k = 1
  · subst k
    exact le_antisymm (maximal (states _ hk)) (one_level.le.trans (all _ hk))
  exact extra_above states ext all le_rfl (by omega : 2 ≤ k) (bit.ge (transpose_allowed _))

/-- Each tested step rules out transpose at its starting register.
The set of tested capacities need only be unbounded. -/
def CofinalIdle (O : QuantumTheory.Family quantumSystem) : Prop :=
  ∀ K, ∃ n, K ≤ size n ∧ Spectator.Idle model.tables n (O (size n)) (O (size (n+1)))

/-- A single extension at each step propagates the upper bound on
controls down from one large capacity, without using restriction in
the laboratory. -/
theorem only_smaller (states : DensityStates O) (ext : Extensions O)
    {k n : ℕ} (hk : 1 ≤ k) (le : k ≤ n) (large : (O n).changes ≤ (family n).changes) :
    (O k).changes ≤ (family k).changes := by
  induction n, le using Nat.le_induction with
  | base => exact large
  | succ m hm ih =>
    apply ih
    obtain ⟨j,hj,extend⟩ := ext m (hk.trans hm)
    intro g hg
    obtain ⟨f,hf,e⟩ := extend g hg
    have onto := (O m).onto g hg
    rw [states m (hk.trans hm)] at e onto
    obtain ⟨u,hu,r⟩ := hj.restrict f (large hf) (face_onto (O := family m) onto e)
    have eq : u = g := LinearMap.ext_on (states_span m) fun x hx =>
      hj.injective ((r x hx).symm.trans (e x hx))
    exact eq ▸ hu

theorem only_turns (states : DensityStates O) (ext : Extensions O)
    (idle : CofinalIdle O) (k : ℕ) (hk : 1 ≤ k) : (O k).changes ≤ (family k).changes := by
  obtain ⟨n,le,h⟩ := idle k
  exact only_smaller states ext hk le (idle_only_turns (states _ (hk.trans le))
    (states _ (Nat.pow_pos (by decide))) h)

theorem exact_of_idle (states : DensityStates O) (ext : Extensions O)
    (idle : CofinalIdle O) (all : AllTurns O) : Exact O :=
  fun k hk => le_antisymm (only_turns states ext idle k hk) (all _ hk)

end
end Theory.ControlDescent
