import math.TruncatedTower
import math.CompactDrive

/-!
# Source comparison for vacuum and single-particle transitions

The operators are bounded matrix units between the vacuum and
normalized one-particle states, including all ordered pairs of these
states. They have definitions on both sides before choosing the
remaining vectors in any energy basis.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open InnerProductSpace HamiltonianDictionary BosonLevels
open scoped InnerProductSpace

abbrev Transition (n : ℕ) := Option (Mode n) × Option (Mode n)

def transition {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (v : Option (Mode n) → H) (a : Transition n) : H →L[ℂ] H := rankOne ℂ (v a.1) (v a.2)

def oneBoson (n : ℕ) : Option (Mode n) → TowerSpace n
  | none => basis 0
  | some i => basis (oneMode i)

def oneTrace (n : ℕ) [NeZero n] : Option (Mode n) → MatrixSpace n
  | none => empty n
  | some i => (‖Slater.single n (size i)‖:ℂ)⁻¹ • Slater.single n (size i)

def bosonZ (n : ℕ) :=
  CompactDrive.functional (towerFlow n) (transition (oneBoson n)) (basis 0)

def traceZ (n : ℕ) [NeZero n] :=
  CompactDrive.functional (matrixFlow n) (transition (oneTrace n)) (empty n)

variable {n : ℕ} [NeZero n]

theorem elementary_map (a : Option (Mode n)) : fromTower n (oneBoson n a) = oneTrace n a := by
  cases a with
  | none => exact on_empty n
  | some i => exact on_single i

theorem transition_map (a : Transition n) (x : TowerSpace n) :
    fromTower n (transition (oneBoson n) a x) = transition (oneTrace n) a (fromTower n x) := by
  rw [transition,transition,rankOne_apply,rankOne_apply,map_smul,
    ← elementary_map,← elementary_map,LinearIsometryEquiv.inner_map_map]

theorem transition_source (J : CompactDrive.Source (Transition n)) : bosonZ n J = traceZ n J := by
  rw [bosonZ,traceZ,← on_empty n]
  exact CompactDrive.matching _ _ _ tower_time transition_map

theorem normalized_source (n : ℕ) [NeZero n] :
    bosonZ n (CompactDrive.silent _) = 1 ∧ traceZ n (CompactDrive.silent _) = 1 :=
  ⟨CompactDrive.normalized _ _ _ (BosonLevels.orthonormal.1 _),
    CompactDrive.normalized _ _ _ (norm_empty n)⟩

theorem truncated_duality (n : ℕ) [NeZero n] :
    CyclicDictionary.Duality (basis (0 : Counts n)) (empty n)
      (action (towerFlow n)) (action (matrixFlow n))
      (fun a => transition (oneBoson n) a) (fun a => transition (oneTrace n) a)
      (bosonZ n) (traceZ n) :=
  ⟨fromTower n,on_empty n,tower_time,transition_map,transition_source⟩

end
end Theory.MatrixOscillator.TraceBasis
