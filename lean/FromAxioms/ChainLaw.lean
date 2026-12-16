import FromAxioms.ChainBoundary
import FromAxioms.FiniteIdentity

/-!
# The finite scalar chain is determined by Euclidean moments

The characterization refers only to Euclidean data. For a fixed state
the limiting distribution is independent of the Hilbert realization.
-/
namespace FromAxioms.ChainLaw
open ChainBoundary ChainTube
open FiniteIdentity (Distribution Represents unique)
open FiniteEdge (Test slice)
open ScalarTransfer (Model)
open FieldProducts (Packet)
open ScalarChain (Slab)
open SmearFourth (Weak)
open Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℝ} {ht : Weak t}
  (j : ι) (v u : Packet) (w : List (Slab ι))

theorem represents (A : Model ht) {L : Distribution ι}
    (r : Reconstructs A j v u w L) : Represents (moment ht j v u w) L := by
  obtain ⟨a,e,l⟩ := r
  obtain ⟨_,h⟩ := family A j v u w
  obtain ⟨_,b,g⟩ := FiniteTube.growth h
  refine ⟨continuation A j v u w,a,e,
    fun p _ => SchwartzEdge.integrable (FiniteEdge.family a b g) p,fun p => ?_⟩
  have d : Tendsto (fun y : ℝ => fun _ : ι => y) (𝓝[>] 0) (FiniteCutoff.approach ι) :=
    tendsto_nhdsWithin_iff.mpr ⟨FiniteCutoff.diag_tendsto,by
      filter_upwards [self_mem_nhdsWithin] with y hy using fun _ => hy⟩
  exact ((l p).2.2.1.comp d).congr (fun y => FiniteCutoff.diagonal _ _ _)

variable (ht)

theorem canonical : ∃! L, Represents (moment ht j v u w) L := by
  obtain ⟨L,r⟩ := reconstruction (ScalarTransfer.build ht) j v u w
  have a := represents j v u w _ r
  exact ⟨L,a,fun _ b => unique b a (fun _ _ => rfl)⟩

def law : Distribution ι := (canonical ht j v u w).exists.choose

theorem data : Represents (moment ht j v u w) (law ht j v u w) :=
  (canonical ht j v u w).exists.choose_spec

theorem characterization (A : Model ht) (L : Distribution ι) :
    Reconstructs A j v u w L ↔ L = law ht j v u w := by
  have k : ∀ R, Reconstructs A j v u w R → R = law ht j v u w :=
    fun R r => unique (represents j v u w A r) (data ht j v u w) (fun _ _ => rfl)
  refine ⟨k L,fun h => ?_⟩
  obtain ⟨R,r⟩ := reconstruction A j v u w
  rwa [h,← k R r]

end
end FromAxioms.ChainLaw
