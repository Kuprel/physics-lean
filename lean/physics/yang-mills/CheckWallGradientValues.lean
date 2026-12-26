import CheckWallGradient
import CheckRegionsValues
import CheckWallArrayValues
import CheckWidthRateValues

/-!
# Spatial differences of ordinary plane responses

A finite reflection-positive Bessel bound controls the squared change of
the entire detector profile by the spatial loss of the energy increment.
The detector cost only involves equal-time correlations.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace MatchedModel
open Real WallLag WilsonAxes WilsonLaplace WilsonInvariant
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem gradient_upper (n : ℕ) :
    ∀ᶠ b in latticeLimit, ∀ (H : AddSubgroup (Site (M.boxSide b))),
      (∀ i : H, i.val timeAxis = 0) → ∀ a, InSlab 0 a → ∀ s,
      M.gradientSum b n H a s ≤ M.planeCost b H a * (2*M.lossReading b n s) := by
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop n)] with b v r
  intro H d a e s
  unfold gradientSum lossReading
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have bound (t : ℝ) : M.sideGradient b n H a i t ≤
      M.planeCost b H a * (2*(M.reading b n - M.lateral b n i t)) := by
    rw [sideGradient,dite_eq_left hi,lateral,dite_eq_left hi]
    exact gradient_box M.data.lattice M.probe_future M.data.periods b M.data.trajectory
      n v r _ H d e
  rw [mul_add,mul_add]
  exact add_le_add (bound s) (bound (-s))

theorem gradient_loss {n : ℕ} {s c : ℝ}
    (h : ∃ᶠ b in latticeLimit, M.gradientTrial b n s c) :
    c*s^2*M.level n ≤ 2*stamp n*M.spatialLoss n s := by
  apply le_of_tendsto_of_tendsto_of_frequently ((M.reading_limit n).const_mul (c*s^2))
    ((M.lossReading_limit n s).const_mul (2*stamp n))
  refine (h.and_eventually (M.gradient_upper n)).mono fun b t => ?_
  obtain ⟨⟨H,d,a,e,y⟩,z⟩ := t
  have v := y.trans_le (mul_le_mul_of_nonneg_left (z H d a e s) (stamp_pos n).le)
  rw [show stamp n * (M.planeCost b H a * (2*M.lossReading b n s)) =
    M.planeCost b H a * (2*stamp n*M.lossReading b n s) by ring] at v
  have p : 0 ≤ M.planeCost b H a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (lt_of_mul_lt_mul_left v p).le

/-- Uniform in the physical displacement. There is no restriction on
its growth because only the upper transverse moment bound is needed. -/
theorem gradient_threshold {c : ℝ} (h : M.GradientTest c) :
    c ≤ 14*M.energyRate := by
  have t := M.coefficient_limit.const_mul 2
  rw [← mul_assoc,show (2:ℝ)*7 = 14 by norm_num] at t
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds t
  refine h.mono fun n u => ?_
  obtain ⟨s,q,r⟩ := u
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos q) (M.level_pos n))
  rw [← mul_assoc c,mul_assoc (2:ℝ)]
  exact (M.gradient_loss r).trans (by
    rw [mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (M.loss_le_coefficient n q.le) (by norm_num))

theorem gradient_rate {c : ℝ} (h : M.GradientTest c) : c/14 ≤ M.energyRate := by
  linarith only [M.gradient_threshold h]

theorem gradient_gap {c : ℝ} (p : 0 < c) (h : M.GradientTest c) :
    let Δ := c/14/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have u : 0 < c/14 := by positivity
  exact ⟨div_pos u (by norm_num),M.data.energy_gap u ((M.fast_iff u).mpr (M.gradient_rate h))⟩

theorem no_gap_gradients (h : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {c : ℝ} (p : 0 < c) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s → ∀ᶠ b in latticeLimit, ¬M.gradientTrial b n s c := by
  have e : ¬M.GradientTest c := fun j => h ⟨_,M.gradient_gap p j⟩
  unfold GradientTest at e
  push Not at e
  exact e

end MatchedModel

theorem matched_of_plane_gradients
    (h : ∀ G, ∃ M : MatchedModel G, ∃ c : ℝ, 0 < c ∧ M.GradientTest c) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,_,a,b⟩ := h G
  exact ⟨M,_,M.gradient_gap a b⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.gradient_upper
#print axioms WilsonPublicCheck.MatchedModel.gradient_threshold
#print axioms WilsonPublicCheck.MatchedModel.gradient_rate
#print axioms WilsonPublicCheck.MatchedModel.no_gap_gradients
#print axioms WilsonPublicCheck.matched_of_plane_gradients
