import math.ProbabilityChart
import math.MeasuredRegisters
import math.PairOmissions

/-! # Finite reconstruction from measured probabilities and observable controls -/
namespace Theory.Reconstruction
open StateCount ModelOperations QubitFromModel QuantumTheory ThreeDimensions
open PairFromModel Matrix TwoBits Turns
noncomputable section

variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V}
/-- Physical hypotheses in the original laboratory coordinates. The
shared lemmas also apply to arbitrary sets of states and readings. -/
def TestLimits {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W) : Prop :=
  UniformClosure O.states O.effects

def OneSector {I : Type*} (S : Set V) (sector : V → I) : Prop :=
  ConstantLabel (S.extremePoints ℝ) sector

open Theory.Laboratory

theorem chart_mix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : Set W} {A : StateCount.System} (C : WeightedChart A R) : Convex ℝ R :=
  convex_of_image (A := A) C.coords C.image

section Actions
open Set PairTables

/-- Implementing each lifted map suffices for invariance of the normalized
coordinates. No closedness or surjectivity of the control presentation is used. -/
theorem stable_of_lifts {A : StateCount.System} {X I : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Group I] {K : Set X}
    (O : Operations A.Space) (C : WeightedChart A K) (inside : (interior K).Nonempty)
    (image : C.coords '' O.states = (fun v => ((1:ℝ),v)) '' K)
    (σ : I →* (X →L[ℝ] X)) (bit : ∀ g, liftChange C inside σ g ∈ O.changes)
    (g : I) : σ g '' K ⊆ K := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx,eq⟩ := image.symm.subset (mem_image_of_mem _ hv)
  let B := bitEquiv C inside
  let f := liftChange C inside σ g
  have read : C.coords (f x) = (1,σ g v) := by
    change B (B.symm (LinearMap.prodMap LinearMap.id (σ g).toLinearMap (C.coords x))) = _
    rw [B.apply_symm_apply,eq]
    rfl
  obtain ⟨w,hw,ew⟩ := image.subset ⟨_,moves _ (bit g) hx,read⟩
  have same : w = σ g v := congrArg Prod.snd ew
  rwa [← same]
end Actions

section Project
/-- A path in the image needs a reachable representative in the chosen
group presentation. This is automatic for the image presentation. -/
def LiftPaths (ρ : G →* (V →L[ℝ] V)) : Prop :=
  ∀ u : Set.range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : Set.range ρ) u →
    ∃ g, Joined (1:G) g ∧ ρ g = u.val
end Project
end
end Theory.Reconstruction
