import checks.CheckLoopSupport
import checks.CheckLoopReverse
import math.LoopPair

/-!
# Site reflection comparison for Wilson rectangles

For any real coupling on a periodic lattice of even side length the
matrix of rectangle values at heights a+b is positive on every pair
of half-heights. This compares the odd midpoint with its even neighbors.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} {i : Axis} {r T n m : ℕ} (ν : Measure g.image)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

theorem site_positive (h : l.val = 2*T) (f : C(Configuration g l,ℝ))
    (u : Uses (front l T ∪ walls l T) f) :
    0 ≤ ∫ U, f U * f (reversal g l U) ∂wilsonLaw g l β ν := by
  have : (productLaw l ν).IsMulRightInvariant := WilsonLocal.haar_right _
  change 0 ≤ ∫ U, (f * f.comp (reversal g l)) U ∂wilsonLaw g l β ν
  rw [law_eq,integral_tilt _ _ (density_pos _)]
  exact reflected_nonneg _ _ (density_pos _) (front_local h g β) (outside l T) (fixed_walls h)
    twice_links (tilt_invariant _ _ _ (reversal_prior ν l) (weight_reversed β)) u
    (fun U V e => u _ _ (reversed_uses h e))

theorem site_test (h : l.val = 2*T) (s : i ≠ timeAxis) (b : n ≤ T) (d : m ≤ T) (r : ℕ) :
    LoopPair.Test (wilsonLaw g l β ν) 1 (archMap g l i r n) (archMap g l i r m)
      ((archMap g l i r n).comp (reversal g l)) ((archMap g l i r m).comp (reversal g l)) := by
  have q : T < l.val := by rw [h]; have p := half_positive h; omega
  intro F c a z
  let f : C(Configuration g l,ℝ) :=
    ⟨fun U => a*F (arch U 0 i timeAxis r n)+z*F (arch U 0 i timeAxis r m),
      (continuous_const.mul (c.comp (arch_cont _ _ _ _ _))).add
        (continuous_const.mul (c.comp (arch_cont _ _ _ _ _)))⟩
  have v : Uses (front l T ∪ walls l T) f := by
    intro U V e
    simp only [f,ContinuousMap.coe_mk,arch_reads (r:=r) s q b e,arch_reads (r:=r) s q d e]
  simp only [ContinuousMap.one_apply,one_mul]
  exact site_positive ν β h f v

theorem site_cross (l : ℕ+) (s : i ≠ timeAxis) (r n m : ℕ) :
    (∫ U, (1 : C(Configuration g l,ℝ)) U *
      (colour g).trace (archMap g l i r n U * (((archMap g l i r m).comp (reversal g l)) U)⁻¹)
        ∂wilsonLaw g l β ν) = W ν β l i r (m+n) := by
  simp only [ContinuousMap.one_apply,one_mul,ContinuousMap.comp_apply,archMap,
    ContinuousMap.coe_mk,reversal,site_stitch _ _ _ _ s]
  exact at_origin _ _ _ _ _ _

theorem site_compare (h : l.val = 2*T) (s : i ≠ timeAxis) (b : n ≤ T) (d : m ≤ T) (r : ℕ) :
    W ν β l i r (m+n)^2 ≤ W ν β l i r (n+n)*W ν β l i r (m+m) :=
  LoopPair.determinant _ _ _ _ _ _ (colour g) (site_test ν β h s b d r)
    (site_cross ν β l s r n n) (site_cross ν β l s r n m)
    (by rw [site_cross ν β l s r m n,add_comm n m]) (site_cross ν β l s r m m)

theorem site_step (h : l.val = 2*T) (s : i ≠ timeAxis) (r k : ℕ) (b : 2*k+2 ≤ l.val) :
    W ν β l i r (2*k+1)^2 ≤ W ν β l i r (2*k)*W ν β l i r (2*k+2) := by
  have w := site_compare ν β h s (show k ≤ T by omega) (show k+1 ≤ T by omega) r
  rwa [show k+1+k=2*k+1 by omega,show k+k=2*k by omega,show k+1+(k+1)=2*k+2 by omega] at w

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.site_positive
#print axioms WilsonPublicCheck.Creutz.site_test
#print axioms WilsonPublicCheck.Creutz.site_cross
#print axioms WilsonPublicCheck.Creutz.site_compare
#print axioms WilsonPublicCheck.Creutz.site_step
