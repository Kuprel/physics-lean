import math.LightFrontCut
import physics.LightFrontBase

/-!
# A light-front cut and its geometric product representation

A cut is a measurable height function on the transverse plane. Its real
subspace is the translate of the common zero-cut space by that height.
Orthogonal channels onto a region and its complement give a scalar
product representation with exactly this closure.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

namespace Cut

def space (C : Cut) : Set One := C.T.symm ⁻¹' (base : Set One)

theorem closed (C : Cut) : IsClosed C.space := base_closed.preimage C.T.symm.continuous

theorem mem (C : Cut) (x : One) : C.T x ∈ C.space ↔ x ∈ base := by
  change C.T.symm (C.T x) ∈ base ↔ x ∈ base
  rw [C.T.symm_apply_apply]

theorem total (C : Cut) (m : ℝ) :
    CyclicIsometry.Total (fun f => C.T (ψ m f)) := by
  intro x h
  have e : FT (C.T.symm x) = 0 := by
    apply LightFront.total m
    intro f
    have b : ⟪C.T (ψ m f),x⟫_ℂ = 0 := h f
    rw [← C.T.symm.inner_map_map,C.T.symm_apply_apply,ψ,← FT.inner_map_map,
      FT.apply_symm_apply] at b
    exact b
  simpa using congrArg (fun z => C.T (FT.symm z)) e

end Cut

namespace Region

theorem combine_mem (B : Region) {x y : One} (a : x ∈ base) (b : y ∈ base) :
    B.combine x y ∈ base := base.add_mem (B.here.extend_base a) (B.there.extend_base b)

def pair (B : Region) (C : Cut) (m : ℝ) (f : Test × Test) :=
  C.T (B.combine (ψ m f.1) (ψ m f.2))

theorem pair_dense (B : Region) (C : Cut) (m : ℝ) : closure (range (B.pair C m)) = C.space := by
  refine Subset.antisymm (closure_minimal ?_ C.closed) ?_
  · rintro _ ⟨f,rfl⟩
    exact (C.mem _).mpr (B.combine_mem (ψ_mem _ _) (ψ_mem _ _))
  intro z hz
  let u := C.T.symm z
  have a : u ∈ base := hz
  have d (w : One) (b : w ∈ base) : w ∈ closure (range (ψ m)) := by rwa [ψ_dense]
  obtain ⟨p,hp,l⟩ := mem_closure_iff_seq_limit.mp (d _ (B.here.pull_base a))
  obtain ⟨q,hq,r⟩ := mem_closure_iff_seq_limit.mp (d _ (B.there.pull_base a))
  have t : Tendsto (fun n => C.T (B.combine (p n) (q n))) atTop (𝓝 z) := by
    have j := C.T.continuous.continuousAt.tendsto.comp
      ((B.here.extend.continuous.continuousAt.tendsto.comp l).add
        (B.there.extend.continuous.continuousAt.tendsto.comp r))
    rw [Channel.decomposition B.here B.there B.measurable] at j
    simpa only [u,C.T.apply_symm_apply,Function.comp_def,combine] using j
  refine mem_closure_of_tendsto t (Eventually.of_forall fun n => ?_)
  obtain ⟨f,hf⟩ := hp n
  obtain ⟨g,hg⟩ := hq n
  exact ⟨(f,g),by rw [← hf,← hg];rfl⟩

def split (B : Region) (C : Cut) (m : ℝ) : ScalarPlane.Split m C.space where
  packet := B.pair C m
  dense := B.pair_dense C m
  gram f g := by
    rw [pair,pair,LinearIsometryEquiv.inner_map_map,combine_inner,ψ_gram,ψ_gram]

theorem same_cut (B D : Region) (C : Cut) (m : ℝ) :
    (B.split C m).left 0 = (D.split C m).left 0 :=
  ScalarPlane.Split.same_cut _ _

end Region

end
end Theory.LightFront
