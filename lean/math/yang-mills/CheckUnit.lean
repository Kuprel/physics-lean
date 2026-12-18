import CheckStrictMass
import CheckCuts
import math.WilsonRatios

/-!
# A test using one local energy insertion in each Wilson box

Compare two reflected variances of the same unit time increment.
Each comparison is in a single finite volume and at a single cutoff.
The site may vary with both indices. The comparison is equivalent
to a lower bound for the decay rate of the unselected energy pair.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

def probe : Raw M.run.family := [(along 1, M.data.energy)]

theorem probe_future : M.probe ∈ Future M.run.family :=
  (single M.data.energy (show 0 < time (along 1) by rw [along_time]; norm_num)).property

theorem probe_trace {t : ℝ} (a : 0 ≤ t) :
    tracePair M.data.lattice M.hierarchy M.probe t = M.energyPair (2+t) := by
  have b : 0 < time (along 1) := by rw [along_time]; norm_num
  have c : 0 < time (along 1 + along t) := by rw [shift_time]; exact add_pos_of_pos_of_nonneg b a
  have d := M.data.single_pair M.data.energy b t c
  rw [along_time,mul_one] at d
  exact d

def samplesAt (n : ℕ) : ℝ := M.excess (2+n)

theorem samples_limit : Tendsto M.samplesAt atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  unfold samplesAt excess
  simpa only [Function.comp_def,sub_self] using
    (M.plateau_limit.comp h).sub_const M.plateau

theorem samples_strict : StrictAnti M.samplesAt := by
  intro m n p
  apply M.excess_strict (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
  exact add_lt_add_right (by exact_mod_cast p) _

theorem samples_hankel : HankelSteps (secondDiff M.samplesAt) := by
  have e : M.samplesAt = fun i : ℕ =>
      tracePair M.data.lattice M.hierarchy M.probe (1*i) - M.plateau := by
    funext i
    rw [one_mul,M.probe_trace (Nat.cast_nonneg _)]
    rfl
  rw [e]
  exact (path M.data.lattice M.data.readings M.probe_future).second_hankel
    (reflection_form _ M.data.trajectory M.data.increasing M.data.readings) zero_le_one M.plateau

theorem second_pos (n : ℕ) : 0 < secondDiff M.samplesAt n :=
  M.samples_hankel.positive M.samples_limit M.samples_strict n

/-- The Wilson wall variance for the increment between times i+1 and i+2. -/
def reading := measured M.data.lattice M.data.periods 1 M.probe

def room (b : ℕ × ℕ) := horizon M.run.family 1 (M.data.periods b.1)

theorem room_limit : Tendsto M.room latticeLimit atTop :=
  horizon_large _ M.data.increasing Nat.zero_lt_one

theorem reading_limit (i : ℕ) :
    Tendsto (fun b => M.reading b i) latticeLimit (𝓝 (secondDiff M.samplesAt (2*i))) := by
  have a := variance_limit M.data.lattice M.data.trajectory M.data.increasing M.data.readings
    M.probe_future (Nat.cast_nonneg 1) (r:=(1:ℕ)* (i:ℝ)) (by positivity)
  rw [(path M.data.lattice M.data.readings M.probe_future).stride_eq (by positivity)
    (by positivity),M.probe_trace (by positivity),M.probe_trace (by positivity),
      M.probe_trace (by positivity)] at a
  simp only [reading,measured,orbit_unfold]
  convert a using 2
  · rfl
  simp only [secondDiff,samplesAt,excess,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

theorem reading_segment : ∀ᶠ b in latticeLimit, Segment (M.reading b) (M.room b) := by
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future] with b v
  exact finite_segment _ M.data.trajectory _ 1 M.probe_future b _ (front_visible v)

theorem samples_contract (a : α ≤ M.energyRate) (i : ℕ) :
    M.samplesAt (i+1) < exp (-α) * M.samplesAt i := by
  have p : 0 < (2:ℝ)+i := by positivity
  by_cases q : 0 < α
  · let t : ℝ := 2+i
    have r : t < t+1 := by linarith
    have k := M.radialData.upper p r.le q a
    have v := M.radialData.pos _ (p.trans r)
    have j : exp (α*(t+1))*M.radialData.Y (t+1) < exp (α*t)*M.radialData.Y t := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ t^3 from (pow_pos p _).le)
      rw [← mul_assoc,← mul_assoc]
      apply lt_of_lt_of_le _ k
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ r p.le (by decide)) (exp_pos _)) v
    unfold samplesAt
    rw [Nat.cast_succ,← add_assoc,← M.radial_excess p,← M.radial_excess (p.trans r),
      exp_neg,← div_eq_inv_mul,lt_div_iff₀ (exp_pos _)]
    apply lt_of_mul_lt_mul_left _ (exp_pos (α*t)).le
    rw [mul_comm _ (exp α),← mul_assoc,← exp_add,show α*t+α = α*(t+1) by ring]
    exact j
  apply (M.samples_strict (Nat.lt_succ_self i)).trans_le
  exact le_mul_of_one_le_left (M.excess_nonneg p) (one_le_exp (neg_nonneg.mpr (le_of_not_gt q)))

theorem rate_of_samples (q : 0 < α)
    (h : ∀ i, M.samplesAt (i+1) ≤ exp (-α)*M.samplesAt i) :
    α ≤ M.energyRate := by
  apply (M.radialData.criterion q).mpr
  refine ⟨M.samplesAt 0 * exp (α*2),frequently_atTop.mpr fun t => ?_⟩
  obtain ⟨n,b⟩ := exists_nat_gt t
  refine ⟨2+n,by linarith,?_⟩
  rw [M.radial_excess (by positivity),mul_assoc,← exp_add,
    show α*2 + -α*(2+n) = (n:ℝ)* -α by ring,exp_nat_mul]
  exact scaled_bound h (exp_pos _).le n

/-- Only two adjacent finite-volume variances are compared. -/
def ProbeTest (ρ : ℝ) := LateRatio latticeLimit M.room M.reading ρ

theorem probe_iff (α : ℝ) :
    M.ProbeTest (exp (-2*α)) ↔ α ≤ M.energyRate := by
  rw [show -2*α = -α + -α by ring,exp_add,← sq]
  constructor
  · intro h
    by_cases a : 0 < α
    · exact M.rate_of_samples a (LateRatio.contract h (exp_pos _) M.reading_segment
        M.reading_limit M.samples_hankel M.samples_limit)
    exact (le_of_not_gt a).trans M.energyRate_nonneg
  · intro h
    exact lateRatio_of_strict (exp_pos _) M.room_limit M.reading_limit M.samples_hankel
      M.samples_limit (M.samples_contract h)

theorem probe_gap (p : 0 < α) (h : M.ProbeTest (exp (-2*α))) :
    Disjoint M.spectrum (Ioo 0 (α/8000000)) :=
  M.data.energy_gap p ((M.fast_iff p).mpr ((M.probe_iff α).mp h))

end MatchedModel

/-- This test is needed for only one local insertion and one chosen
refinement for each gauge group. -/
theorem matched_of_probe
    (h : ∀ G, ∃ M : MatchedModel G, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ M.ProbeTest ρ) :
    UnsolvedTargets.yangMillsGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,ρ,p,b,a⟩ := h G
  have u : 0 < -(log ρ)/2 := by linarith [log_neg p b]
  refine ⟨M,_,by positivity,M.probe_gap u ?_⟩
  rwa [show -2*(-log ρ/2) = log ρ by ring,exp_log p]

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.reading_limit
#print axioms WilsonPublicCheck.MatchedModel.second_pos
#print axioms WilsonPublicCheck.MatchedModel.probe_iff
#print axioms WilsonPublicCheck.MatchedModel.probe_gap
#print axioms WilsonPublicCheck.matched_of_probe
