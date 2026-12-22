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

theorem samples_hankel : HankelSteps (secondDiff M.samplesAt) := by
  have e : M.samplesAt = fun i : ℕ =>
      tracePair M.data.lattice M.hierarchy M.probe (1*i) - M.plateau := by
    funext i
    rw [one_mul,M.probe_trace (Nat.cast_nonneg _)]
    rfl
  rw [e]
  exact (path M.data.lattice M.data.readings M.probe_future).second_hankel
    (reflection_form _ M.data.trajectory M.data.increasing M.data.readings) zero_le_one M.plateau

/-- The Wilson wall variance for the increment between times i+1 and i+2. -/
def reading := measured M.data.lattice M.data.periods 1 M.probe

def room (b : ℕ × ℕ) := horizon M.run.family 1 (M.data.periods b.1)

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

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.reading_limit
