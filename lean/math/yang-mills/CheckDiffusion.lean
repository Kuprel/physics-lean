import CheckWidthRate
import math.WilsonDiffusion

/-!
# Spatial sign changes for the Wilson energy increment

At squared distance d times the time separation, the normalized
correlation tends to the same explicit profile on each spatial axis.
No limit is assumed to have a strictly positive exponential rate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Wilson Wilson.ObservablePhases Reflected Reflected.EuclideanData

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {s : ℕ → ℝ} {d : ℝ}

theorem covariant_density : Quartic.Covariant timeAxis M.data.density := by
  intro x p
  exact ⟨M.data.responses x,fun R => M.data.responses_turn p R timeAxis timeAxis timeAxis timeAxis⟩

def offAxis (i : Axis) (n : ℕ) (r : ℝ) :=
  WilsonLaplace.increment timeAxis M.data.density (Quartic.point timeAxis i (stamp n) r)

def scaledDistance (d : ℝ) (n : ℕ) := sqrt (d*stamp n)

theorem scaledDistance_limit (p : 0 ≤ d) :
    Tendsto (fun n => scaledDistance d n ^ 2 / stamp n) atTop (𝓝 d) := by
  apply tendsto_const_nhds.congr
  intro n
  rw [scaledDistance,Real.sq_sqrt (mul_nonneg p (stamp_pos n).le),
    mul_div_cancel_right₀ _ (stamp_pos n).ne']

end MatchedModel

end
end WilsonPublicCheck

#print axioms Theory.WilsonLaplace.Quartic.expansion
#print axioms Theory.WilsonLaplace.Quartic.profile_eq
#print axioms Theory.WilsonLaplace.Quartic.increment_limit
