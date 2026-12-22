import checks.CheckSlabCenter
import CheckOddProjectionValues
import math.WallProjection

/-!
# A reflection form for separated translates of any detector

Reflect the detector within its own slab, then move both copies
forward. This produces the ordinary autocorrelation at a separation
of one slab width plus the sum of the forward displacements.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror
variable {g : GaugeGroup} {l : ℕ+} (ν : Measure g.image)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (a b : C(Configuration g l,ℂ))

def cost (a : C(Configuration g l,ℂ)) : ℝ :=
  moment (wilsonLaw g l β ν) a a

omit [ν.IsHaarMeasure] in
theorem cost_nonneg : 0 ≤ cost ν β a := square_pos ν β a

theorem forward (s : ℕ) :
    rp ν β (later s a) b = rp ν β a (later s b) := by
  let f (U : Configuration g l) := star (a (advance g l s (reversal g l U))) * b U
  have c : Continuous f := by unfold f; fun_prop
  change (∫ U, f U ∂wilsonLaw g l β ν).re = _
  rw [← wilson_integral_advance ν β s c]
  unfold rp reflect
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  change star (a (advance g l s (timeMirrorLinks (advance g l s U)))) * b (advance g l s U) = _
  rw [advance_mirror]
  rfl

theorem interchange (s : ℕ) :
    rp ν β a (later s b) = rp ν β b (later s a) := by
  rw [← forward,rp,reflect_swap]
  rfl

theorem later_cost (s : ℕ) : cost ν β (later s a) = cost ν β a :=
  moment_map (advance g l s) (shift_law ν (jump l s) β) a a

theorem middle_cost (L : ℕ) : cost ν β (a.comp (middle L g l)) = cost ν β a :=
  moment_map (middle L g l) ((reversal_law ν l β).comp (shift_law ν (jump l (2*L)) β)) a a

theorem reflected_cost : cost ν β (a.comp (reversal g l)) = cost ν β a :=
  moment_map _ (reversal_law ν l β) a a

omit [ν.IsHaarMeasure] in
theorem twice_product :
    |2*moment (wilsonLaw g l β ν) a b| ≤ cost ν β a + cost ν β b := by
  have c := cost_nonneg ν β (a-b)
  have d := cost_nonneg ν β (a-(-1:ℝ) • b)
  have w := WallProjection.symmetry (μ:=wilsonLaw g l β ν) a b
  unfold cost at *
  simp only [moment_id,sub_left,sub_right,scale_left,scale_right] at c d w ⊢
  exact abs_le.mpr ⟨by linarith only [d,w],by linarith only [c,w]⟩

omit [ν.IsHaarMeasure] in
theorem cost_sub : cost ν β (a-b) ≤ 2*cost ν β a + 2*cost ν β b := by
  have h := (abs_le.mp (twice_product ν β a b)).1
  have w := WallProjection.symmetry (μ:=wilsonLaw g l β ν) a b
  unfold cost at *
  simp only [moment_id,sub_left,sub_right] at h w ⊢
  linarith only [h,w]

theorem ceiling (s : ℕ) : |rp ν β a (later s a)| ≤ cost ν β a := by
  have h := twice_product ν β (later s a) (a.comp (reversal g l))
  rw [later_cost,reflected_cost,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have e : moment (wilsonLaw g l β ν) (later s a) (a.comp (reversal g l)) =
      rp ν β a (later s a) := by rw [moment_id]; rfl
  rw [e] at h
  linarith only [h]

theorem behind (L s : ℕ) :
    rp ν β (a.comp (middle L g l)) (later s a) =
      moment (wilsonLaw g l β ν) (later (s+2*L) a) a := by
  have e : later (2*L) ((a.comp (middle L g l)).comp (reversal g l)) = a := by
    apply ContinuousMap.ext
    intro U
    change a (timeMirrorLinks (advance g l (2*L) (timeMirrorLinks (advance g l (2*L) U)))) = a U
    rw [advance_mirror,twice_links]
  have m := moment_map (advance g l (2*L)) (shift_law ν (jump l (2*L)) β) (later s a)
    ((a.comp (middle L g l)).comp (reversal g l))
  change moment _ (later (2*L) (later s a)) (later (2*L) _) = _ at m
  rw [e,Rectangle.later_add] at m
  rw [m,moment_id]
  rfl

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.cost
#print axioms WilsonPublicCheck.SlabReflection.cost_nonneg
#print axioms WilsonPublicCheck.SlabReflection.forward
#print axioms WilsonPublicCheck.SlabReflection.interchange
#print axioms WilsonPublicCheck.SlabReflection.later_cost
#print axioms WilsonPublicCheck.SlabReflection.middle_cost
#print axioms WilsonPublicCheck.SlabReflection.reflected_cost
#print axioms WilsonPublicCheck.SlabReflection.twice_product
#print axioms WilsonPublicCheck.SlabReflection.cost_sub
#print axioms WilsonPublicCheck.SlabReflection.ceiling
#print axioms WilsonPublicCheck.SlabReflection.behind
