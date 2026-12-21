import checks.CheckWallAverages
import math.SlabDifference

/-!
# Passing a good wall prediction through a spatial sum

A predictor scoring at least 1 minus eta squared of the true signal
has autocorrelations within four eta times that signal. For a sum of
N translates the bound acquires a factor N squared.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ} {f a : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {η U : ℝ}

theorem cross_small (h : l.val = 2*T) (v : InSlab T f) (u : InSlab T a)
    (p : 0 < η) (e : rp ν β a a ≤ η^2*U) (r : rp ν β f f ≤ 4*U) :
    |rp ν β a f| ≤ 2*η*U := by
  have c := reflection_positive ν β h _ (u.sub (in_scale v (η/2)))
  have d := reflection_positive ν β h _ (u.sub (in_scale v (-η/2)))
  have w := mul_le_mul_of_nonneg_left r (sq_nonneg η)
  unfold rp at e w ⊢
  simp only [sub_left,sub_right,scale_left,scale_right,reflect_swap ν l β f a] at c d
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith only [d,w,e]) p,
    le_of_mul_le_mul_left (by linarith only [c,w,e]) p⟩

theorem correlate (h : l.val = 2*T) (v : InSlab T f) (u : InSlab T a)
    (p : 0 < η) (e : rp ν β (a-f) (a-f) ≤ η^2*U) (r : rp ν β f f ≤ 4*U)
    (t : rp ν β a a ≤ 4*U) (k : ℕ) :
    |rp ν β a (copiesAt z a k) - rp ν β f (copiesAt z f k)| ≤ 4*η*U := by
  have d := abs_le.mp (cross_small ν β h (half_copies z u k) (u.sub v) p e
    (by rwa [copies_square]))
  have w := abs_le.mp (cross_small ν β h v (half_copies z (u.sub v) k) p
    (by rwa [copies_square]) r)
  rw [copies_sub] at w
  unfold rp at w d ⊢
  simp only [sub_left,reflect_swap ν l β (copiesAt z a k) f,
    reflect_swap ν l β (copiesAt z f k) f] at w
  simp only [sub_left] at d
  exact abs_le.mpr ⟨by linarith only [w,d],by linarith only [w,d]⟩

theorem collected_error (h : l.val = 2*T) (v : InSlab T f) (u : OnWalls T a)
    (p : 0 < η) (b : η ≤ 1) (r : (1-η^2)*rp ν β f f ≤ score (wilsonLaw g l β ν) f a)
    (N : ℕ) :
    let B := collect z N a
    let G := collect z N f
    let D := (N:ℝ)^2*rp ν β f f
    rp ν β B B ≤ 4*D ∧
      ∀ k, |rp ν β B (copiesAt z B k) - rp ν β G (copiesAt z G k)| ≤ 4*η*D := by
  intro B G D
  have w : 0 ≤ rp ν β f f := reflection_positive ν β h _ v
  obtain ⟨e,y⟩ := high_score ν β h v u p b r
  have t := (sum_cost ν β z h (in_half u) N).trans
    (mul_le_mul_of_nonneg_left y (sq_nonneg (N:ℝ)))
  rw [mul_left_comm _ 4] at t
  refine ⟨t,correlate ν β z h (collected z v N) (collected z (in_half u) N) p ?_ ?_ t⟩
  · have c := (sum_cost ν β z h ((in_half u).sub v) N).trans
      (mul_le_mul_of_nonneg_left e (sq_nonneg (N:ℝ)))
    rw [collect_sub,mul_left_comm _ (η^2)] at c
    exact c
  have c : rp ν β G G ≤ D := sum_cost ν β z h v N
  have d : 0 ≤ D := mul_nonneg (sq_nonneg _) w
  linarith only [c,d]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.cross_small
#print axioms WilsonPublicCheck.SideMirror.correlate
#print axioms WilsonPublicCheck.SideMirror.collected_error
