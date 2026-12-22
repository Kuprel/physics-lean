import CheckSpatialUniform
import CheckDiffusionValues

/-!
# Uniform finite-box sampling of the spatial increment

At fixed separation the displaced response converges uniformly on every
compact set of physical spatial offsets. This allows the observing site
to be chosen after the period and cutoff are known.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology Real
noncomputable section
open YangMills Wilson Wilson.ObservablePhases Reflected Reflected.EuclideanData
open WilsonAxes WilsonLaplace WilsonInvariant
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {C : WilsonFamily g} {n : ℕ}

namespace MatchedModel
open SpatialSampling
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

open WilsonInvariant.Data

theorem ratio_uniform (n : ℕ) {K : Set Spacetime} (k : IsCompact K) (e : planeSet K)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ z, ∀ hz : z ∈ K,
      |M.response b n (M.offset b z (e z hz)) / M.reading b n -
        M.continuumResponse n z / M.level n| < ε := by
  have d := half_pos (mul_pos p (M.level_pos n))
  filter_upwards [M.response_uniform n k e d,
    Metric.tendsto_nhds.mp (M.reading_limit n) _ d,
    (M.reading_limit n).eventually (lt_mem_nhds (M.level_pos n)),M.response_max,
    M.room_limit.eventually (eventually_ge_atTop n)] with b h u v t q z hz
  rw [Real.dist_eq] at u
  exact ratio_error v (M.level_pos n) ((t n q).2 _) (h z hz) u

open scoped InnerProductSpace

variable {D ε : ℝ}

/-- Uniform on every bounded interval of squared distance divided by time. -/
theorem uniform_scale {i : Axis} (a : i ∈ side timeAxis) (D : ℝ) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℝ, r^2/stamp n ≤ D →
      |M.offAxis i n r / M.level n - shape (M.energyRate*(r^2/stamp n))| < ε := by
  by_contra q
  rw [eventually_atTop] at q
  push Not at q
  choose N u s v b using q
  have y : Tendsto N atTop atTop := tendsto_atTop_mono u tendsto_id
  have c (n : ℕ) : s n ^ 2 / stamp (N n) ∈ Icc 0 D :=
    ⟨div_nonneg (sq_nonneg _) (stamp_pos _).le,v n⟩
  obtain ⟨d,_,φ,k,g⟩ := isCompact_Icc.tendsto_subseq c
  have h := M.offAxis_along a (s:=fun n => s (φ n)) (y.comp k.tendsto_atTop) g
  have ct : Continuous (fun r => shape (M.energyRate*r)) := by unfold shape; fun_prop
  have l := (h.sub ((ct.tendsto d).comp g)).abs
  rw [sub_self,abs_zero] at l
  obtain ⟨n,t⟩ := (l.eventually (gt_mem_nhds p)).exists
  exact (b (φ n)).not_gt t

/-- Control every spatial position in the search region simultaneously,
including the rounding of its coordinates in the original boxes. -/
theorem profile_uniform (D : ℝ) (p : 0 < ε) :
    ∀ᶠ x in lateBoxes, ∀ z, ∀ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D →
      |M.response x.2 x.1 (M.offset x.2 z e) / M.signal x -
        shape (M.energyRate*(‖z‖^2/stamp x.1))| < ε := by
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side timeAxis).card)
  apply eventually_curry_iff.mpr
  filter_upwards [M.uniform_scale a D (half_pos p)] with n h
  filter_upwards [M.ratio_uniform n (ball_compact n D) (fun _ b => b.1) (half_pos p)]
    with b k z e q
  have v := k z ⟨e,q⟩
  rw [M.response_radial n a e] at v
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add v (h ‖z‖ q)).trans_eq (add_halves ε))

theorem flat_ball (h : M.energyRate = 0) (D : ℝ) (p : 0 < ε) :
    ∀ᶠ x in lateBoxes, ∀ z, ∀ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D →
      (1-ε)*M.signal x < M.response x.2 x.1 (M.offset x.2 z e) := by
  filter_upwards [M.signal_pos,M.profile_uniform D p] with x v k z e q
  have a := k z e q
  rw [h,zero_mul,show shape 0 = 1 by norm_num [shape]] at a
  exact (lt_div_iff₀ v).mp (by linarith only [(abs_lt.mp a).1])

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.profile_uniform
#print axioms WilsonPublicCheck.MatchedModel.flat_ball
