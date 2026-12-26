import math.DropletExperiment
import math.DropletStrong
import math.TraceGraphRecovery

/-!
# Recovering closed trace fields from positive-height data

Neither the polynomial core nor the fermion plane appears in the
measurement rule. Both enter the proof that it works.
-/
namespace Theory.FiniteHolography
noncomputable section
set_option autoImplicit false
open MatrixOscillator Filter Topology

variable {n : ℕ} [NeZero n] {D : Data n}

theorem Reads.on_word (h : Reads D) (a : Letter n) (w : List (Letter n)) :
    Tendsto (fun y => channel D a y (particleState w)) atTop
      (𝓝 (particleState (a::w))) := by
  apply (Droplet.Multipole.word a w).congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [h.ext (calibrated n),channel,measurements,ite_eq_left hy]
  rfl

theorem Reads.projections (h : Reads D) (a : Letter n) :
    GraphLimit.Approaches (channel D a) (FieldGraph.graph particleState a) := by
  apply TraceCap.criterion a _ (h.on_word a)
  intro w
  simp_rw [channel_adjoint]
  exact h.on_word _ _

theorem Reads.domain (h : Reads D) (a : Letter n) (x z : ParticleSpace n) :
    follows D a x z ↔ (x,z) ∈ (FieldGraph.field particleState a).graph :=
  ((h.projections a).membership x z).trans ((particle_core n).field_graph a x z).symm

theorem Reads.graph (h : Reads D) (a : Letter n) (x z : MatrixSpace n) :
    (x,z) ∈ (FieldGraph.field matrixState a).graph ↔
      follows D a (unitary n x) (unitary n z) := by
  rw [h.domain]
  exact (implements n).1.2 _ _ _

theorem Reads.probes (h : Reads D) (i : FieldGraph.Probe (Letter n)) (x : ParticleSpace n) :
    Tendsto (fun y => observed D y i x) atTop (𝓝 (FieldGraph.probe particleState i x)) :=
  (h.projections i.1).blocks _ _ x

theorem Reads.probe_eq (h : Reads D) :
    observable D = FieldGraph.probe (particleState (n := n)) :=
  funext fun i => funext fun x => (h.probes i x).limUnder_eq

theorem Reads.matching (h : Reads D) (i : FieldGraph.Probe (Letter n)) (x : MatrixSpace n) :
    Tendsto (fun y => observed D y i (unitary n x)) atTop
      (𝓝 (unitary n (FieldGraph.probe matrixState i x))) := by
  rw [(dictionary n).2]
  exact h.probes i _

end
end Theory.FiniteHolography
