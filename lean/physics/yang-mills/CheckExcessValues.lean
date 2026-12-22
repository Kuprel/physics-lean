import CheckExcess
import CheckPowerValues

/-!
# Strict excess at every finite separation
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

theorem excess_pos (p : 0 < r) : 0 < M.excess r := by
  refine (M.excess_nonneg p).lt_of_ne ?_
  intro u
  obtain ⟨e,h,b⟩ := M.model.spectrum_facts.2.2
  have a : 0 < 16000000 * e := by positivity
  have k := M.data.energy_gap a (M.flat_fast p u.symm a)
  exact Set.disjoint_left.mp k h ⟨b,by linarith⟩

theorem excess_strict : StrictAntiOn M.excess (Ioi 0) := by
  intro t p s q b
  have h := M.energy_power.choose_spec.2.2 t s p b.le
  apply h.2.trans_lt
  have k : t/s < 1 := (div_lt_one q).mpr b
  exact mul_lt_of_lt_one_left (M.excess_pos p)
    (pow_lt_one₀ (div_nonneg (le_of_lt p) (le_of_lt q)) k (by decide : (6:ℕ) ≠ 0))

theorem density_above (p : 0 < r) :
    M.plateau < WilsonLaplace.value timeAxis M.data.density r := by
  rw [M.data.density_axis p]
  exact sub_pos.mp (M.excess_pos p)

def radialData : WilsonInvariant.Data :=
  system M.data.density_balance M.data.density_positive M.data.density_anti M.density_limit
    fun _ p => M.density_above p

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.excess_pos
#print axioms WilsonPublicCheck.MatchedModel.excess_strict
