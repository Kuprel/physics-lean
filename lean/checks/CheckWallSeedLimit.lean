import checks.CheckWallSeedBox

/-!
# The maximum response of a seed

For any detector a row score times L squared is bounded by
L squared times W squared times the unit bending cost.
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
open WallDifferences

variable {g : GaugeGroup} {l : ℕ+} {T W K N : ℕ} {a f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {ε : ℝ}

variable {L : ℕ} {X : ℝ}

theorem unit_cross_bound (h : l.val = 2*T) (v : InSlab T f) (u : OnWalls T a)
    (p : 0 < W) :
    2*cross (observe ν β z f a) 1 W 0 - rp ν β a a ≤ (W:ℝ)^2 *
      rp ν β (gradient (gradient f z) z) (gradient (gradient f z) z) := by
  let G := gradient (gradient f z) z
  have v₁ : InSlab T (gradient f z) := v.sub (half_move z v)
  have v₂ : InSlab T G := v₁.sub (half_move z v₁)
  have q (j : ℕ) : 2*(W:ℝ)*cross (observe ν β z f a) 1 1 j ≤
      (W:ℝ)^2*rp ν β G G + rp ν β a a := by
    have t := mixed_cost ν β z h v₂ u (r:=1) (s:=(W:ℝ)) (X:=(W:ℝ)^2*rp ν β G G)
      (by norm_num) (by rw [one_pow,one_mul]) (j+1)
    rw [one_mul] at t
    have r := second_reading ν β z f a j
    rw [cross]
    dsimp only [G] at t ⊢
    rw [← r] at t
    linarith only [(abs_le.mp t).1]
  have t := long_cross W 1 0 q
  rw [swap] at t
  dsimp only [G] at t
  apply le_of_mul_le_mul_left _ (show 0 < (W:ℝ) by positivity)
  linarith only [t]

theorem seed_limit (h : l.val = 2*T) (v : InSlab T f) (u : OnWalls T a)
    (p : 0 < W) (s : 0 < L) (t : seedTrial ν β z L W X f a) :
    X ≤ (L:ℝ)^2*((W:ℝ)^2*rp ν β (gradient (gradient f z) z) (gradient (gradient f z) z)) := by
  obtain ⟨B,b,q,y⟩ := t
  obtain ⟨r,d⟩ := seed_scale s b (sum_seed ν β z h u q) y
  have a₁ := collected_wall z u L
  have a₂ : OnWalls T (r • collect z L a) := fun U V k => congrArg (r • ·) (a₁ U V k)
  apply d.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t := unit_cross_bound ν β z h v a₂ p
  rw [← row_cross ν β z h u]
  refine le_trans (le_of_eq ?_) t
  simp only [cross,rise_reading,scaled_copies,rp,scale_left,scale_right]
  ring

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.unit_cross_bound
#print axioms WilsonPublicCheck.SideMirror.seed_limit
