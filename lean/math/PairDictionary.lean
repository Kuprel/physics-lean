import math.TraceShiftGraph
import math.ShiftOperators
import math.TowerDictionary

/-!
# The quadratic trace in the occupation dictionary

A common unitary intertwines both unbounded fields and the entire
Hamiltonian graph. The bounded sources may mix graph projections
with all transitions between the vacuum and one-particle states.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis BosonLevels FieldGraph HamiltonianDictionary
variable {n : ℕ} [NeZero n] (h : 2 ≤ n)

theorem generators_match (n : ℕ) [NeZero n] :
    Conjugates (Stone.generator (towerFlow n)) (Stone.generator (matrixFlow n))
      (fromTower n) := HamiltonianDictionary.transport tower_time

theorem fields_match (b : Bool) :
    Conjugates ((weights h).operator b) (field matrixState (letter h b)) (fromTower n) := by
  intro x y
  rw [OccupationShift.Shift.graph_pair,full_graph]

abbrev Channel (n : ℕ) := Transition n ⊕ (Bool × Bool × Bool)

def towerProbe : Channel n → TowerSpace n →L[ℂ] TowerSpace n :=
  Sum.elim (transition (oneBoson n))
    (fun a => GraphDictionary.block ((weights h).graph a.1) a.2.1 a.2.2)

def matrixProbe : Channel n → MatrixSpace n →L[ℂ] MatrixSpace n :=
  Sum.elim (transition (oneTrace n))
    (fun a => GraphDictionary.block (graph matrixState (letter h a.1)) a.2.1 a.2.2)

theorem probe_match (a : Channel n) (x : TowerSpace n) :
    fromTower n (towerProbe h a x) = matrixProbe h a (fromTower n x) := by
  rcases a with a|⟨b,i,j⟩
  · exact transition_map a x
  exact (GraphDictionary.equivalence ((weights h).graph b)
    (graph matrixState (letter h b)) (fromTower n)).mpr
      (fun z => closed_correspondence h b z.ofLp.1 z.ofLp.2) i j x

def towerZ := CompactDrive.functional (towerFlow n) (towerProbe h) (basis 0)
def matrixZ := CompactDrive.functional (matrixFlow n) (matrixProbe h) (empty n)

theorem mixed_source (J : CompactDrive.Source (Channel n)) : towerZ h J = matrixZ h J := by
  rw [towerZ,matrixZ,← on_empty n]
  exact CompactDrive.matching _ _ _ tower_time (probe_match h)

theorem normalized : towerZ h (CompactDrive.silent _) = 1 ∧
    matrixZ h (CompactDrive.silent _) = 1 :=
  ⟨CompactDrive.normalized _ _ _ (BosonLevels.orthonormal.1 _),
    CompactDrive.normalized _ _ _ (norm_empty n)⟩

theorem quadratic_duality :
    CyclicDictionary.Duality (basis (0 : Counts n)) (empty n)
      (action (towerFlow n)) (action (matrixFlow n))
      (fun a => towerProbe h a) (fun a => matrixProbe h a)
      (towerZ h) (matrixZ h) :=
  ⟨fromTower n,on_empty n,tower_time,probe_match h,mixed_source h⟩

end
end Theory.MatrixOscillator.PairMode
