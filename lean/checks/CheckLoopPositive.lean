import checks.CheckLoopBond
import checks.CheckWilsonVolume
import CheckCutoffValues
import math.CreutzLimit

/-!
# Strict positivity for every microscopic Creutz ratio in a physical square

The loops are computed with the actual matched Wilson law. For any
fixed physical side lengths, all placements in their next unit square
have positive expectation for all sufficiently large physical periods
and all sufficiently fine cutoffs. The cutoff threshold can be chosen
uniformly over all these periods and side lengths below the period.
This supplies the positivity clause of U27.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open UnsolvedTargets.Infrared PerturbativeMatching Reflected Real

theorem uniform_running {d : ℕ → ℕ} {b : ℝ} {β : ℕ → ℕ → ℝ}
    (a : WilsonDyadic.LogSlope d β b) (h : StrictMono d) (p : 0 < b) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ v, K < β n v := by
  have r : Tendsto (fun n => log (d n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.tendsto_atTop)
  filter_upwards [a (b/2) (by positivity),r.eventually (eventually_gt_atTop 0),
    r.eventually (eventually_gt_atTop (2*K/b))] with n x y z
  intro v
  have g := (lt_div_iff₀ y).mp (lt_sub_iff_add_lt.mp (abs_lt.mp (x v)).1)
  linarith only [g,(div_lt_iff₀ p).mp z]

variable {G : WilsonPublicCheck.Volume.Group} (M : WilsonPublicCheck.Volume.Run G) (i : Axis)

def table : Loops where
  denominator k := (M.1.family.denominator k).val
  W v k := W M.1.family.haar (M.1.family.beta k v) (M.1.family.period v * M.1.family.denominator k) i

theorem fine_mesh : Tendsto (table M i).denominator atTop atTop :=
  M.1.family.denominatorStrict.tendsto_atTop

theorem cold (K : ℝ) : ∀ᶠ n in atTop, ∀ v, K < M.1.family.beta n v :=
  uniform_running (admissible_slope M.2.admissible) M.1.family.denominatorStrict
    (YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple G.property)) K

theorem all_sizes (s : i < timeAxis) {ε : ℝ} (p : 0 < ε) (q : ε < 1) :
    ∀ᶠ n in atTop, ∀ v r t : ℕ, r < (M.1.family.period v * M.1.family.denominator n).val →
      t < (M.1.family.period v * M.1.family.denominator n).val →
      0 < (1-ε)^(r*t) ∧ (1-ε)^(r*t) ≤ (table M i).W v n r t := by
  have := M.1.family.probability
  have := M.1.family.invariantHaar
  obtain ⟨K,k⟩ := eventually_atTop.1 (uniform_seed i M.1.family.haar p s)
  filter_upwards [cold M K,cold M 0] with n u a
  intro v r t x y
  let C := M.1.family
  let l := C.period v * C.denominator n
  have h := even_period M.2.trajectory n v
  have z : 4 ∣ l.val := dvd_mul_of_dvd_left (M.2.trajectory.periodFour v) _
  have w : 4 ≤ l.val := Nat.le_of_dvd l.pos z
  have m : 2 ≤ half C n v := by
    change l.val = 2*half C n v at h
    omega
  have e := k _ (u v).le l
  have b := sub_pos.mpr q
  have g := loop_area C.haar (C.beta n v) h m (a v).le s.ne (b.trans_le e) x y
  exact ⟨pow_pos b _,(pow_le_pow_left₀ b.le e _).trans g.2⟩

theorem all_positive (s : i < timeAxis) :
    ∀ᶠ n in atTop, ∀ v r t : ℕ, r < (M.1.family.period v * M.1.family.denominator n).val →
      t < (M.1.family.period v * M.1.family.denominator n).val →
      0 < (table M i).W v n r t := by
  filter_upwards [all_sizes M i s (by norm_num : 0 < (1/2:ℝ)) (by norm_num)] with n h
  intro v r t a b
  obtain ⟨p,q⟩ := h v r t a b
  exact p.trans_le q

theorem room {R a k v : ℕ} (h : R+1 < (M.1.family.period v).val)
    (u : a ≤ (M.1.family.denominator k).val) :
    R*(M.1.family.denominator k).val+a < (M.1.family.period v*M.1.family.denominator k).val := by
  have t := Nat.mul_lt_mul_of_pos_right h (M.1.family.denominator k).pos
  rw [Nat.succ_mul] at t
  exact lt_of_le_of_lt (Nat.add_le_add_left u _) t

theorem full_square (s : i < timeAxis) (R T : ℕ) :
    ∀ᶠ v in atTop, ∀ᶠ k in atTop,
      Theory.Creutz.positive ((table M i).W v k) (R*(table M i).denominator k)
        (T*(table M i).denominator k) ((table M i).denominator k) := by
  filter_upwards [M.1.family.periodStrict.tendsto_atTop.eventually
    (eventually_gt_atTop (max (R+1) (T+1)))] with v w
  filter_upwards [all_positive M i s] with k a
  intro x y u t
  exact a v _ _ (room M (lt_of_le_of_lt (le_max_left _ _) w) u)
    (room M (lt_of_le_of_lt (le_max_right _ _) w) t)

theorem four_corners (s : i < timeAxis) (R T : ℕ) :
    ∀ᶠ v in atTop, ∀ᶠ k in atTop, (table M i).positive R T v k := by
  filter_upwards [full_square M i s R T] with v h
  filter_upwards [h] with k u
  intro a b x y
  have z : 1 ≤ (table M i).denominator k := (M.1.family.denominator k).pos
  exact u a b (x.trans z) (y.trans z)

theorem static_iff (s : i < timeAxis) (R : ℕ) (z : ℝ) :
    (table M i).staticForce R z ↔
      ∃ f : ℕ → ℝ, (∀ᶠ T in atTop, infiniteBox ((table M i).force R T) (f T)) ∧
        Tendsto f atTop (𝓝 z) := by
  constructor
  · rintro ⟨f,h,l⟩
    exact ⟨f,h.mono (fun _ t => t.2),l⟩
  rintro ⟨f,h,l⟩
  exact ⟨f,h.mono (fun T t => ⟨four_corners M i s R T,t⟩),l⟩

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.uniform_running
#print axioms WilsonPublicCheck.Creutz.table
#print axioms WilsonPublicCheck.Creutz.fine_mesh
#print axioms WilsonPublicCheck.Creutz.cold
#print axioms WilsonPublicCheck.Creutz.all_sizes
#print axioms WilsonPublicCheck.Creutz.all_positive
#print axioms WilsonPublicCheck.Creutz.room
#print axioms WilsonPublicCheck.Creutz.full_square
#print axioms WilsonPublicCheck.Creutz.four_corners
#print axioms WilsonPublicCheck.Creutz.static_iff
