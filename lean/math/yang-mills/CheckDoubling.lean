import CheckLayers
import math.WilsonDoubling

/-!
# Comparing the energy signal across two distances

The degree-seven loss allows, for example, three powers from a sum
over a spatial region and two powers from each of two correlations.
Both measurements are in the same Wilson box at the same cutoff.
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

theorem samples_bound (n : ℕ) : ((n:ℝ)+1)^6 * M.samplesAt n ≤ M.excess 1 := by
  have p := M.excess_nonneg (show (0:ℝ) < 2+n by positivity)
  have b := (M.energy_power.choose_spec.2.2 1 (2+n) zero_lt_one (by linarith)).2
  change M.samplesAt n ≤ (1/(2+(n:ℝ)))^6 * M.excess 1 at b
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm] at b
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)+1 ≤ 2+n) 6) p).trans b

theorem reading_bound (n : ℕ) :
    ((n:ℝ)+1)^8 * secondDiff M.samplesAt (2*n) ≤ M.excess 1 := by
  rw [show (8:ℕ) = 6+2 by decide,pow_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (M.samples_hankel.even_bound M.samples_limit n)
    (by positivity)).trans (M.samples_bound n)

def DoubleTest : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ᶠ b in latticeLimit,
    M.reading b (2*n) ≤ C*((n:ℝ)+1)^7 * (M.reading b n)^2

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.reading_bound
