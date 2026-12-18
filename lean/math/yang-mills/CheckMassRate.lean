import CheckExcess

/-!
# The exact exponential rate of the energy-density correlation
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

/-- Limit of the nonincreasing effective masses of the centered correlation. -/
def energyRate : ℝ := M.radialData.rate

theorem energyRate_nonneg : 0 ≤ M.energyRate := M.radialData.rate_nonneg

theorem fast_iff (p : 0 < α) :
    M.data.Fast α M.data.energy ↔ α ≤ M.energyRate := by
  constructor
  · rintro ⟨A,_,h⟩
    apply (M.radialData.criterion p).mpr
    refine ⟨A^2, Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    rw [M.radial_excess (by linarith)]
    have u : Tendsto (fun s : ℝ => t+s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have v := tendsto_const_nhds (x := M.energyPair t) |>.sub (M.plateau_limit.comp u)
    apply le_of_tendsto v
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    have a := h (t/2) s (by linarith) hs
    rw [show 2*(t/2) = t by ring,mul_pow,sq (exp _),← exp_add,
      show -α*(t/2) + -α*(t/2) = -α*t by ring] at a
    exact a
  · intro h
    refine M.fast_of_exp (exp α * M.radialData.Y 1)
      (mul_nonneg (exp_pos _).le (M.radialData.pos _ zero_lt_one).le) ?_
    intro t ht
    rw [← M.radial_excess (by linarith)]
    exact M.radialData.exponential p h ht

theorem gap_of_energyRate (p : 0 < M.energyRate) :
    Disjoint M.spectrum (Ioo 0 (M.energyRate/8000000)) :=
  M.data.energy_gap p ((M.fast_iff p).mpr le_rfl)

/-- One may test the bound at arbitrarily large radii. Monotonicity
then gives the same bound at every positive radius. -/
theorem mass_lower_iff (a : 0 ≤ α) :
    α ≤ M.energyRate ↔ ∃ᶠ r in atTop,
      α^2 * M.excess r ≤ WilsonLaplace.value timeAxis (box M.data.density) r := by
  have test (r : ℝ) (p : 0 < r) :
      α^2 * M.excess r ≤ WilsonLaplace.value timeAxis (box M.data.density) r ↔
        α ≤ M.radialData.localMass r := by
    change α^2 * M.excess r ≤ M.radialData.L r ↔ _
    rw [← M.radial_excess p,← M.radialData.mass_eq p,
      mul_le_mul_iff_of_pos_right (M.radialData.pos _ p)]
    exact sq_le_sq₀ a (M.radialData.mass_nonneg _)
  constructor
  · intro h
    exact ((eventually_gt_atTop 0).mono fun t b =>
      (test t b).mpr (h.trans (M.radialData.rate_le b))).frequently
  intro h
  exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds M.radialData.rate_limit
    ((h.and_eventually (eventually_gt_atTop 0)).mono fun t b => (test t b.2).mp b.1)

end MatchedModel

/-- A lower bound on the Laplacian relative to the centered pair suffices
along any unbounded set of separations, on one refinement per group. -/
theorem matched_of_laplacian
    (h : ∀ G, ∃ M : MatchedModel G, ∃ α : ℝ, 0 < α ∧
      ∃ᶠ r in atTop, α^2 * M.excess r ≤
        WilsonLaplace.value timeAxis (box M.data.density) r) :
    UnsolvedTargets.yangMillsGap := by
  apply matched_of_energy
  intro G
  obtain ⟨M,α,p,h⟩ := h G
  exact ⟨M,α,p,(M.fast_iff p).mpr ((M.mass_lower_iff p.le).mpr h)⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.fast_iff
#print axioms WilsonPublicCheck.MatchedModel.mass_lower_iff
#print axioms WilsonPublicCheck.MatchedModel.gap_of_energyRate
#print axioms WilsonPublicCheck.matched_of_laplacian
