import CheckStrongCrossing

/-!
# Spatial second differences in a zero-rate limit

Write L(s) for the loss of the reflected signal after translation.
At late times of small decay rate some integer d far beyond any
fixed multiple of √t must have L(2d) very close to 4 L(d). The
integer grid is exact on every cutoff in the Wilson trajectory.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open WilsonForms WilsonForms.Combo

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ} {D s q : ℝ}

theorem side_even (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    M.offAxis i n (-s) = M.offAxis i n s :=
  Quartic.increment_same M.covariant_density a a (neg_sq s) (stamp_pos _)

end MatchedModel
end
end WilsonPublicCheck
