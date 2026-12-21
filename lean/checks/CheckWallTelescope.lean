import checks.CheckWallFrontier
import math.WallTelescoping

/-!
# Translating an arbitrary wall detector against a spatial gradient

Reflection positivity in time bounds a sum of spatial overlaps by the
squared norm of the endpoint difference. The covariance matrix of
the detector translates need not be estimated.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+} {T N : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {a f : C(Configuration g l,ℂ)}

theorem pair_control (h : l.val = 2*T) (u : OnWalls T a) (v : InSlab T f) (c : ℝ) :
    2*c*rp ν β a f ≤ rp ν β a a + c^2*rp ν β f f := by
  have b := reflection_positive ν β h _ ((in_half u).sub (in_scale v c))
  unfold rp
  rw [sub_left,sub_right,sub_right,scale_left,scale_right,scale_left,scale_right,
    reflect_swap ν l β f a] at b
  linarith only [b]

theorem common_shift (a f : C(Configuration g l,ℂ)) (k : ℕ) :
    rp ν β (copiesAt z a k) (copiesAt z f k) = rp ν β a f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copiesAt,copiesAt,moved_pair,ih]

theorem sum_gradient (a f : C(Configuration g l,ℂ)) (k : ℕ) :
    ∑ i ∈ Finset.range k, rp ν β (copiesAt z a (i+1)) (gradient f z) =
      rp ν β (copiesAt z a k) (f-copiesAt z f k) := by
  have e (i : ℕ) : rp ν β (copiesAt z a (i+1)) (gradient f z) =
      rp ν β (copiesAt z a (i+1)) f - rp ν β (copiesAt z a i) f := by
    have j : rp ν β (copiesAt z a (i+1)) (moved f z) = rp ν β (copiesAt z a i) f :=
      moved_pair ν β z _ _
    unfold gradient; unfold rp at j ⊢
    rw [sub_right,j]
  simp_rw [e]
  rw [Finset.sum_range_sub (fun i => rp ν β (copiesAt z a i) f),copiesAt]
  have j := common_shift ν β z a f k
  unfold rp at *
  rw [sub_right,j]

theorem unit_drift (h : l.val = 2*T) (u : OnWalls T a)
    (v : InSlab T (moved f z-f)) (j : ℕ) :
    8*(rp ν β (copiesAt z a j) f - rp ν β (copiesAt z a (j+1)) f) ≤
      rp ν β a a + 16*rp ν β (moved f z-f) (moved f z-f) := by
  have b := pair_control ν β h (copies_wall z u (j+1)) v 4
  rw [copies_square] at b
  have e : rp ν β (copiesAt z a (j+1)) (moved f z) = rp ν β (copiesAt z a j) f :=
    moved_pair ν β z _ _
  have r : rp ν β (copiesAt z a (j+1)) (moved f z-f) =
      rp ν β (copiesAt z a j) f - rp ν β (copiesAt z a (j+1)) f := by
    unfold rp at *
    rw [sub_right,e]
  rw [r] at b
  linarith only [b]

theorem detector_drop (h : l.val = 2*T) (u : OnWalls T a)
    (v : InSlab T (f-copiesAt z f N)) (j : InSlab T (moved (gradient f z) z-gradient f z))
    (p : 0 < N) {E : ℝ} (e : 0 ≤ E)
    (q : E ≤ score (wilsonLaw g l β ν) (gradient f z) a)
    (short : 16*rp ν β (f-copiesAt z f N) (f-copiesAt z f N) ≤ (N:ℝ)^2*E)
    (step : 16*rp ν β (moved (gradient f z) z-gradient f z)
      (moved (gradient f z) z-gradient f z) ≤ E) :
    ∃ i : ℕ, 2*i ≤ N ∧ E/4 ≤
      rp ν β a (gradient f z) - rp ν β (copiesAt z a (2*i)) (gradient f z) - rp ν β a a/4 := by
  rw [score,wall_rp ν β h u,wall_rp ν β h u] at q
  have b := reflection_positive ν β h _ (in_half u)
  refine WallTelescoping.even_shift (fun i => rp ν β (copiesAt z a i) (gradient f z))
    p (add_nonneg e b) q step short (fun c => ?_) (unit_drift ν β z h u j)
  rw [sum_gradient]
  have w := pair_control ν β h (copies_wall z u N) v c
  rw [copies_square] at w
  exact w

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.pair_control
#print axioms WilsonPublicCheck.SideMirror.common_shift
#print axioms WilsonPublicCheck.SideMirror.sum_gradient
#print axioms WilsonPublicCheck.SideMirror.unit_drift
#print axioms WilsonPublicCheck.SideMirror.detector_drop
