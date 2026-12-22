import math.ChainFields

/-!
# Joint continuity in every field of every scalar packet

Each field may vary continuously in its own slab-supported Schwartz
space, with a common parameter in any first-countable space. Taking the
parameter space to be the product of the test spaces lets all fields
and the joint time test vary independently. Slab widths are fixed.
-/
namespace Theory.JointFields
open ChainFields
open BulkDistribution (Test)
open FieldProducts (Packet)

open PacketJoin (append delay)
open ParameterTube (Linear)

open ScalarChain (Slab assemble)
open Filter Topology
noncomputable section

variable {d : ℝ} {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]

local instance (r : ℝ) : IsUniformAddGroup (sources r) :=
  IsUniformInducing.isUniformAddGroup (sources r).subtype ⟨rfl⟩

local instance (r : ℝ) : FirstCountableTopology (sources r) :=
  (sources r).isEmbedding_subtype.isInducing.firstCountableTopology

/-- Uniform boundedness along every convergent parameter sequence
turns separate continuity into continuity along the diagonal. -/
theorem diagonal (F : sources d → Z → ℂ) (a : ∀ z, Linear (fun x => F x z))
    (b : ∀ x, Continuous (F x)) (f : Z → sources d) (c : Continuous f) :
    Continuous (fun z => F (f z) z) := by
  have := baire d
  choose L e using a
  refine continuous_iff_seqContinuous.mpr ?_
  intro u z h
  let T := fun n => L (u n)
  have t (x : sources d) : Tendsto (fun n => T n x) atTop (𝓝 (F x z)) := by
    simp only [T,e]
    exact ((b x).tendsto z).comp h
  have j : UniformEquicontinuous (DFunLike.coe ∘ T) :=
    PolynormableSpace.banach_steinhaus (fun x => (t x).isVonNBounded_range ℝ)
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have q := half_pos hε
  have r := ((c.tendsto z).comp h).eventually
    (Metric.equicontinuousAt_iff_right.mp (j.equicontinuous (f z)) _ q)
  filter_upwards [r,Metric.tendsto_nhds.mp (t (f z)) _ q] with n hn kn
  have i := hn n
  simp only [Function.comp_apply,T,e] at i kn
  exact (dist_triangle _ (F (f z) (u n)) _).trans_lt
    ((add_lt_add (by rwa [dist_comm]) kn).trans_eq (add_halves _))

abbrev Block (d : ℝ) := {v : Packet // ThreePackets.Fits v d}

def empty (d : ℝ) : Block d :=
  ⟨⟨0,Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩

def cons (f : sources d) (a : Block d) : Block d :=
  ⟨append (single f) a.val,fits_append (fits f) a.property⟩

def packet : List C(Z,sources d) → Z → Block d
  | [], _ => empty d
  | f::l, z => cons (f z) (packet l z)

variable {ι : Type} [Fintype ι] (j : ι)

def slab (i : ι) (hd : 0 < d) (v : Block d) : Slab ι := ⟨i,v.val,d,hd,v.property⟩

structure Entry (ι Z : Type) [TopologicalSpace Z] where
  gap : ι
  width : ℝ
  pos : 0 < width
  fields : List C(Z,sources width)

def slabs (l : List (Entry ι Z)) (z : Z) : List (Slab ι) :=
  l.map fun a => slab a.gap a.pos (packet a.fields z)

end
end Theory.JointFields
