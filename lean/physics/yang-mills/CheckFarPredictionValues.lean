import CheckFarPrediction
import CheckLossValues

/-!
# A two-plane approximation test for the far wall

The additional signal supplied by the far wall, given the near one,
is a variance loss on the displaced half. Translate the displacement
out of the loss and into the observable. A fit to that observable on
the original two planes can then be tested on a wider strip.

For each fixed insertion distance one can first take the lattice limit.
The available four-copy bound may depend on this distance. The product
of the two square budgets has to grow subquadratically in the physical
period, with no restriction on the number of terms in a fit.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem far_fraction_zero (a : M.SubquadraticFits) :
    Tendsto M.farPart lateBoxes (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [M.signal_pos] with y u
    exact hx.trans_le (div_nonneg (M.far_bounds _ _).1 u.le)
  intro x hx
  apply eventually_curry_iff.mpr
  filter_upwards [a] with i h
  filter_upwards [(M.far_vanishes i h).eventually_lt ((M.reading_limit i).const_mul x)
    (mul_pos hx (M.second_pos _)),(M.reading_limit i).eventually
      (lt_mem_nhds (M.second_pos _))] with b v p
  exact (div_lt_iff₀ p).mpr v

theorem near_fraction_limit (a : M.SubquadraticFits) :
    Tendsto M.nearPart lateBoxes (𝓝 (1-Real.exp (-2*M.energyRate))) := by
  simpa only [sub_add_cancel,add_zero] using M.normalized_loss.add (M.far_fraction_zero a)

/-- Under the fit hypothesis, loss at the near wall alone recovers the
sharp exponential decay rate. Only a cofinal lower bound is needed. -/
theorem rate_of_near_fits (a : M.SubquadraticFits) {α : ℝ}
    (h : ∃ᶠ x in lateBoxes, 1 - Real.exp (-2*α) ≤ M.nearPart x) :
    α ≤ M.energyRate := by
  have w := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (M.near_fraction_limit a) h
  have v : Real.exp (-2*M.energyRate) ≤ Real.exp (-2*α) := by linarith
  linarith only [Real.exp_le_exp.mp v]

theorem gap_of_near_fits (a : M.SubquadraticFits)
    {δ : ℝ} (p : 0 < δ) (h : ∃ᶠ x in lateBoxes, δ ≤ M.nearPart x) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have w := p.trans_le (le_of_tendsto_of_tendsto_of_frequently
    tendsto_const_nhds (M.near_fraction_limit a) h)
  have y := Real.exp_lt_one_iff.mp (sub_pos.mp w)
  have z : 0 < M.energyRate := by linarith
  exact ⟨_,by positivity,M.gap_of_energyRate z⟩

/-- A persistent near loss without a gap forces poor fits at a fixed
tolerance along arbitrarily large boxes, at arbitrarily late distances. -/
theorem fit_obstruction (g : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {δ : ℝ} (p : 0 < δ) (h : ∃ᶠ x in lateBoxes, δ ≤ M.nearPart x) :
    ∃ᶠ i in atTop, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ b in latticeLimit, ¬M.FitsFar b i ε := by
  by_contra z
  apply g
  apply M.gap_of_near_fits _ p h
  filter_upwards [not_frequently.mp z] with i t ε e
  exact (not_frequently.mp (fun k => t ⟨ε,e,k⟩)).mono fun _ h => not_not.mp h

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.far_fraction_zero
#print axioms WilsonPublicCheck.MatchedModel.near_fraction_limit
#print axioms WilsonPublicCheck.MatchedModel.gap_of_near_fits
#print axioms WilsonPublicCheck.MatchedModel.fit_obstruction
