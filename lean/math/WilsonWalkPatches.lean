import math.WilsonLayerLoss

/-!
# A uniform decay rate from one finite pattern

Restriction of Haar measure to any copy of the pattern is exact.
This gives the same expected loss in each layer, even on lattices
of different sizes.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

open WilsonWalk MarkovAverage

variable {J : Type} [Fintype J] (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsHaarMeasure] (ν : Measure (J → G)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]


def onPatch (i : J ↪ I) (F : C(J → G,ℝ)) : C(I → G,ℝ) :=
  ⟨fun U => F (U ∘ i),F.continuous.comp (continuous_pi fun j => continuous_apply (i j))⟩

omit [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype J] in
theorem onPatch_local (i : J ↪ I) (F : C(J → G,ℝ)) : Uses (range i) (onPatch i F) := by
  intro U V h
  exact congrArg F (funext fun j => h (mem_range_self j))

omit [T2Space G] in
theorem patch_integral (i : J ↪ I) (F : C(J → G,ℝ)) :
    (∫ U, onPatch i F U ∂μ) = ∫ v, F v ∂ν := by
  let f : (I → G) →* (J → G) := ⟨⟨fun U => U ∘ i,rfl⟩,fun _ _ => rfl⟩
  have h : MeasurePreserving f μ ν := MonoidHom.measurePreserving
    (continuous_pi fun j => continuous_apply (i j)) i.injective.surjective_comp_right
    (by rw [measure_univ,measure_univ])
  rw [← h.map_eq,integral_map h.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  rfl

def patchRate (K : ℝ) (F : C(J → G,ℝ)) := exp (-K) * ∫ v, F v ∂ν

theorem patchRate_range {K : ℝ} {F : C(J → G,ℝ)} {v : J → G} (k : 0 ≤ K)
    (p : 0 < F v) (b : ∀ z, F z ∈ Icc 0 1) :
    patchRate ν K F ∈ Ioc 0 1 := by
  have h := F.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun z => (b z).1) p.ne' (μ := ν)
  have y : (∫ z, F z ∂ν) ≤ 1 := by
    simpa using integral_mono (int_cont ν F) (integrable_const (1 : ℝ))
      (fun z => (b z).2)
  exact ⟨mul_pos (exp_pos _) h,mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr k)) h.le y⟩


def patchLayers [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)
    {X : Type*} {height : X → ℕ} {R : ℕ} {K : ℝ}
    (law : Law (I → G)) (v : law.mean = mean μ D) (i : X → J ↪ I)
    (sep : ∀ x y, height y + R ≤ height x → Disjoint (range (i x)) (range (i y)))
    (cost : ∀ x, LocalCost D (range (i x)) K)
    (F : C(J → G,ℝ)) (b : ∀ z, F z ∈ Icc 0 1) :
    Layers law height (fun x => onPatch (i x) F) R (patchRate ν K F) :=
  localLayers μ p law v (fun x => range (i x)) sep cost
    (fun x => onPatch_local (i x) F) (fun _ _ => (b _).1) (fun _ _ => (b _).2)
    (fun x => patch_integral μ ν (i x) F)


end
end Theory.WilsonResampling
