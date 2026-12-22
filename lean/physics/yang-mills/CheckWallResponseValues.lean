import CheckWallResponse
import CheckSpatialValues

/-!
# Detecting a change of the energy increment from the two walls

Use an ordinary least-squares score under the Wilson probability. A trial
observable may depend on both walls and may be chosen separately in each
box. Reflection positivity identifies the exact best score, including the
mixed term between two different times.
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

namespace MatchedModel
open Real WallResponse

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem one_ratio_limit :
    Tendsto (fun x => M.signal (laterBox 1 x) / M.signal x)
      lateBoxes (𝓝 (exp (-2*M.energyRate))) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub M.normalized_loss
  rw [sub_sub_cancel] at h
  apply h.congr'
  filter_upwards [M.signal_pos] with x pos
  dsimp only [nearPart,farPart]
  rw [← sub_div,M.loss_balance]
  change 1 - (M.signal x - M.signal (laterBox 1 x)) / M.signal x = _
  rw [sub_div,div_self pos.ne',sub_sub_cancel]

/-- This is the ordered limit of finite-box ratios. The denominator
is eventually positive for every fixed shift. -/
theorem reading_ratio_limit (j : ℕ) :
    Tendsto (fun x => M.signal (laterBox j x) / M.signal x)
      lateBoxes (𝓝 (exp (-2*M.energyRate)^j)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [M.signal_pos] with x pos
    exact (div_self pos.ne').symm
  | succ j ih =>
    rw [pow_succ]
    apply (ih.mul (M.one_ratio_limit.comp (laterBox_tendsto j))).congr'
    filter_upwards [(laterBox_tendsto j).eventually M.signal_pos] with x pos
    dsimp only [Function.comp_apply]
    rw [div_mul_div_comm,mul_comm (M.signal (laterBox j x)),
      mul_div_mul_right _ _ pos.ne']
    rfl

def responseValue (j : ℕ) (q : ℝ) (x : ℕ × ℕ × ℕ) :=
  M.signal (laterBox (2*j) x) - 2*q*M.signal (laterBox j x) + q^2*M.signal x

theorem response_maximum (j : ℕ) (q : ℝ) :
    ∀ᶠ x in lateBoxes, IsGreatest (M.wallScores j q x) (M.responseValue j q x) := by
  apply eventually_curry_iff.mpr
  apply Eventually.of_forall
  intro i
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop (i+2*j))] with b a h
  exact scores_max M.data.lattice M.probe_future 1 M.data.periods b M.data.trajectory i j q a h

/-- The exact normalized maximum, including the choice of coefficient
which makes every detector asymptotically ineffective. -/
theorem wall_response_limit (j : ℕ) (q : ℝ) :
    Tendsto (fun x => M.responseValue j q x / M.signal x) lateBoxes
      (𝓝 ((exp (-2*M.energyRate)^j - q)^2)) := by
  have h := ((M.reading_ratio_limit (2*j)).sub
    ((M.reading_ratio_limit j).const_mul (2*q))).add_const (q^2)
  rw [Nat.mul_comm 2 j,pow_mul,show (exp (-2*M.energyRate)^j)^2 -
    2*q*exp (-2*M.energyRate)^j + q^2 = (exp (-2*M.energyRate)^j - q)^2 by ring] at h
  apply h.congr'
  filter_upwards [M.signal_pos] with x pos
  dsimp only [responseValue]
  rw [add_div,sub_div,mul_div_cancel_right₀ _ pos.ne',mul_div_assoc, Nat.mul_comm 2 j]

theorem signal_step_lt :
    ∀ᶠ x in lateBoxes, M.signal (laterBox 1 x) < exp (-2*M.energyRate) * M.signal x := by
  apply eventually_curry_iff.mpr
  apply Eventually.of_forall
  intro i
  filter_upwards [M.strict_net_loss i] with b a
  rw [M.loss_balance] at a
  change M.reading b (i+1) < exp (-2*M.energyRate) * M.reading b i
  linarith only [a]

theorem signal_shift_lt {j : ℕ} (hj : 0 < j) :
    ∀ᶠ x in lateBoxes, M.signal (laterBox j x) < exp (-2*M.energyRate)^j * M.signal x := by
  induction j, hj using Nat.le_induction with
  | base => simpa only [pow_one] using M.signal_step_lt
  | succ j _ ih =>
    filter_upwards [ih,(laterBox_tendsto j).eventually M.signal_step_lt] with x v w
    rw [pow_succ',mul_assoc]
    exact w.trans (mul_lt_mul_of_pos_left v (exp_pos _))

/-- One trial suffices per box, without any requirement that the trial
be optimal. A cofinal set of separations, periods and cutoffs suffices. -/
def WallChange (j : ℕ) (u : ℝ) : Prop :=
  ∃ᶠ x in lateBoxes, ∃ s ∈ M.wallScores j 1 x, u * M.signal x < s

theorem wall_change_le {j : ℕ} {u : ℝ} (h : M.WallChange j u) :
    u ≤ (exp (-2*M.energyRate)^j - 1)^2 := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (M.wall_response_limit j 1)
  refine ((h.and_eventually M.signal_pos).and_eventually (M.response_maximum j 1)).mono ?_
  rintro x ⟨⟨⟨s,hs,b⟩,p⟩,a⟩
  exact (le_div_iff₀ p).mpr (b.le.trans (a.2 hs))

/-- Finite separations strictly beat the limiting threshold whenever
that threshold is positive. This preserves the endpoint in the test. -/
theorem wall_change_iff {j : ℕ} (hj : 0 < j) {u : ℝ} (hu : 0 < u) :
    M.WallChange j u ↔ u ≤ (exp (-2*M.energyRate)^j - 1)^2 := by
  refine ⟨M.wall_change_le,fun h => ?_⟩
  let r := exp (-2*M.energyRate)^j
  have l : r < 1 := by
    have a : r ≤ 1 := pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith only [M.energyRate_nonneg]))
    refine a.lt_of_ne ?_
    intro e
    change u ≤ (r-1)^2 at h
    rw [e,sub_self,zero_pow (by decide : 2 ≠ 0)] at h
    exact hu.not_ge h
  apply Eventually.frequently
  filter_upwards [M.signal_pos,M.signal_shift_lt hj,M.response_maximum j r,
    M.response_maximum j 1] with x p v z a
  refine ⟨_,a.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right h p.le) ?_⟩
  have t : 0 ≤ M.responseValue j r x := z.2 (M.zero_score j r x)
  have b := mul_pos (sub_pos.mpr l) (sub_pos.mpr v)
  change (r-1)^2 * M.signal x < _
  change 0 < (1-r)*(r*M.signal x - M.signal (laterBox j x)) at b
  unfold responseValue at t ⊢
  linarith only [t,b]

theorem wall_rate_iff {j : ℕ} (hj : 0 < j) {α : ℝ} (ha : 0 < α) :
    M.WallChange j ((exp (-2*α)^j - 1)^2) ↔ α ≤ M.energyRate := by
  have a : exp (-2*α)^j < 1 := pow_lt_one₀ (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith)) hj.ne'
  have b : exp (-2*M.energyRate)^j ≤ 1 := pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith only [M.energyRate_nonneg]))
  rw [M.wall_change_iff hj (sq_pos_of_ne_zero (sub_ne_zero.mpr a.ne)),
    sub_sq_comm _ 1, sub_sq_comm (exp (-2*M.energyRate)^j) 1,
    sq_le_sq₀ (sub_nonneg.mpr a.le) (sub_nonneg.mpr b),sub_le_sub_iff_left,
    pow_le_pow_iff_left₀ (exp_pos _).le (exp_pos _).le hj.ne',exp_le_exp]
  constructor <;> intro h <;> linarith

theorem gap_of_wall_change {j : ℕ} {u : ℝ} (hu : 0 < u) (h : M.WallChange j u) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have p : 0 < M.energyRate := by
    refine M.energyRate_nonneg.lt_of_ne (fun z => ?_)
    have t := M.wall_change_le h
    simp [← z] at t
    exact hu.not_ge t
  exact ⟨_,by positivity,M.gap_of_energyRate p⟩

end MatchedModel

theorem matched_of_wall_change
    (h : ∀ G, ∃ M : MatchedModel G, ∃ j u, 0 < u ∧ M.WallChange j u) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,_,_,p,t⟩ := h G
  exact ⟨M,M.gap_of_wall_change p t⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.response_maximum
#print axioms WilsonPublicCheck.MatchedModel.wall_response_limit
#print axioms WilsonPublicCheck.MatchedModel.wall_change_iff
#print axioms WilsonPublicCheck.MatchedModel.wall_rate_iff
#print axioms WilsonPublicCheck.matched_of_wall_change
