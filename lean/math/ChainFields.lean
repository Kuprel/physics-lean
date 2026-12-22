import math.ChainTube
import math.FiniteCutoff
import math.FiniteIdentity
import math.ParameterTube
import math.SchwartzComplete

/-!
# Varying the spacetime tests of a scalar chain

A source in a closed positive-time slab can be varied in its full
Schwartz topology. First isolate the field inside the Euclidean moment.
Continuity and linearity then pass through all time continuations and
the joint distributional limit. This result concerns Euclidean slab
smearings and the independent real-time translations of their packets.
-/
namespace Theory.ChainFields
open BulkDistribution (Test Plane)
open FieldProducts (Packet)

open PacketJoin (append delay join)
open ScalarChain (Slab assemble)

open ParameterTube (Linear)

open Topology Set
noncomputable section

def sources (d : ℝ) : Submodule ℝ Test where
  carrier := {f | ∀ z : Plane, z.1 ∉ Icc (0:ℝ) d → f z = 0}
  add_mem' := by
    intro f g a b z h
    change f z + g z = 0
    rw [a z h,b z h,add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro r f a z h
    change r • f z = 0
    rw [a z h,smul_zero]

variable {d : ℝ}

theorem closed (d : ℝ) : IsClosed (sources d : Set Test) := by
  let T := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Plane ℝ
  have e : (sources d : Set Test) =
      ⋂ z : Plane, ⋂ (_ : z.1 ∉ Icc (0:ℝ) d), {f : Test | T f z = 0} := by
    ext f
    simp only [mem_iInter,mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ z).continuous.comp T.continuous)
      continuous_const

local instance (d : ℝ) : IsUniformAddGroup (sources d) :=
  IsUniformInducing.isUniformAddGroup (sources d).subtype ⟨rfl⟩

local instance (d : ℝ) : FirstCountableTopology (sources d) :=
  (sources d).isEmbedding_subtype.isInducing.firstCountableTopology

theorem baire (d : ℝ) : BaireSpace (sources d) := by
  have : CompleteSpace Test := SchwartzComplete.complete
  have : CompleteSpace (sources d) := (closed d).isComplete.completeSpace_coe
  have : (uniformity (sources d)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  infer_instance

def single (f : sources d) : Packet where
  length := 1
  f _ := f.val
  slab _ := by
    refine ⟨⌈d⌉₊,fun z h => ?_⟩
    have q : z.1 ∈ Icc (0:ℝ) d := by_contra fun v => h (f.property z v)
    exact ⟨q.1,q.2.trans (Nat.le_ceil d)⟩

theorem fits (f : sources d) : ThreePackets.Fits (single f) d :=
  fun _ z h => by_contra fun v => h (f.property z v)

/-- A distinguished field can occur between arbitrary spectators in a packet. -/
def slot (a b : Packet) (f : sources d) := append a (append (single f) b)

variable {ι : Type} (j : ι)

variable [Fintype ι]

theorem fits_append {a b : Packet} (ha : ThreePackets.Fits a d)
    (hb : ThreePackets.Fits b d) : ThreePackets.Fits (append a b) d := by
  intro i
  change Fin (a.length+b.length) at i
  change ∀ z, Fin.append a.f b.f i z ≠ 0 → 0 ≤ z.1 ∧ z.1 ≤ d
  induction i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact ha j
  | right j => rw [Fin.append_right]; exact hb j

def window (i : ι) (a b : Packet) (q : 0 < d)
    (ha : ThreePackets.Fits a d) (hb : ThreePackets.Fits b d) (f : sources d) : Slab ι :=
  ⟨i,slot a b f,d,q,fits_append ha (fits_append (fits f) hb)⟩

end
end Theory.ChainFields
