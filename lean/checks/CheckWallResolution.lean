import CheckMirror
import math.WallDecision

/-!
# Finite rational comparisons for the physical Wilson density

The input contains the action, a target, the reference field and
the visible links. A pass or a rejection compares the exact optimum
to the required fraction. No detector or integral occurs in the
definition of the input tables.
-/
namespace WilsonPublicCheck.WallResolution
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set TopologicalSpace
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallSearch
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+}

def reference (ε : ℝ) (F : C(Configuration g l,ℂ)) :=
  ε • WallPayoff.pair (reversal g l) F F

def passes (β ε : ℝ) (A : Set (Link l)) (F f : C(Configuration g l,ℂ)) :=
  Pass (denseSeq (Configuration g l)) A (density (action g l β)) f (reference ε F)

def fails (β ε : ℝ) (A : Set (Link l)) (F f : C(Configuration g l,ℂ)) :=
  Fail (denseSeq (Configuration g l)) A (density (action g l β)) f (reference ε F)

variable (ν : Measure g.image) [IsProbabilityMeasure ν] (β ε : ℝ)
    (A : Set (Link l)) (F f : C(Configuration g l,ℂ))

theorem reference_mean :
    mean (productLaw l ν) (density (action g l β)) (reference ε F) =
      ε * reflect (wilsonLaw g l β ν) (reversal g l) F F := by
  let μ := productLaw l ν
  let D := density (action g l β)
  have h : IsProbabilityMeasure (tilt μ D) := tilt_prob _ _ (density_pos _)
  rw [law_eq,reference,map_smul,smul_eq_mul,← integral_tilt _ _ (density_pos _),
    WallPayoff.pair_integral]

theorem verdict [ν.IsHaarMeasure] :
    let V := ε * reflect (wilsonLaw g l β ν) (reversal g l) F F
    let Q := wallVariance (productLaw l ν) (density (action g l β)) (density_pos _) Aᶜ f +
      ‖∫ x, f x ∂wilsonLaw g l β ν‖^2
    (passes β ε A F f ↔ V < Q) ∧ (fails β ε A F f ↔ Q < V) := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  dsimp only
  rw [← reference_mean ν β ε F,law_eq,passes,fails,pass_iff (productLaw l ν) (density_pos _)
    (denseRange_denseSeq _),fail_iff (productLaw l ν) (density_pos _) (denseRange_denseSeq _)]
  exact ⟨Iff.rfl,Iff.rfl⟩

end
end WilsonPublicCheck.WallResolution

#print axioms WilsonPublicCheck.WallResolution.reference
#print axioms WilsonPublicCheck.WallResolution.passes
#print axioms WilsonPublicCheck.WallResolution.fails
#print axioms WilsonPublicCheck.WallResolution.reference_mean
#print axioms WilsonPublicCheck.WallResolution.verdict
