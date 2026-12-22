import CheckRegions
import CheckOffsetsValues

/-!
# Recovering Wilson wall fluctuations from a spatial region

Spatial reflection estimates on the full lattice control the extra
variance recovered when a region's boundary is augmented by its interior.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open Mirror WilsonAxes WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

theorem regional_bound :
    ∀ᶠ b in latticeLimit, ∀ n, n ≤ M.room b →
      ∀ (A S : M.Area b), M.Compatible b A S → ∀ (i : Axis) (e : i ∈ side timeAxis)
      (s : Finset ℕ) (K : ℕ), (∀ j ∈ s, j ≤ K) → Spatial.Separated (M.oneStep b e) A S s →
        s.card * M.capture b n A S ≤ 2 * M.reading b n +
          4*s.card*(K:ℝ)^2 * M.lossReading b n 1 := by
  filter_upwards [M.response_max,visible_eventually M.data.lattice M.data.trajectory
    M.data.increasing 1 M.probe_future] with b d v
  intro n r A S a i e s K k t
  exact (Spatial.boxes M.data.lattice M.probe_future M.data.periods b M.data.trajectory
    _ a s K k t n v r).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (M.side_loss (d n r).2 e) (by positivity)) _)

/-- In a theory with spectrum accumulating at zero, adding the interior
recovers a vanishing fraction of the signal, uniformly over regions
admitting enough separated translates on the square-root scale. -/
theorem diffuse_of_no_gap (a : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε : ℝ} (q : 0 < ε) :
    ∃ m : ℕ, ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit,
    ∀ (A S : M.Area b), M.Compatible b A S → ∀ (i : Axis) (e : i ∈ side timeAxis)
    (s : Finset ℕ) (K : ℕ), m ≤ s.card → (K:ℝ)^2 ≤ D * stamp n →
      (∀ j ∈ s, j ≤ K) → Spatial.Separated (M.oneStep b e) A S s →
      M.capture b n A S ≤ ε * M.reading b n := by
  obtain ⟨m,c⟩ := exists_nat_gt (4/ε)
  refine ⟨m,fun D p => ?_⟩
  filter_upwards [M.lossless_of_no_gap a (by positivity : 0 < ε/(8*D))] with n h
  filter_upwards [M.regional_bound,M.lossReading_bounds,h,
    M.room_limit.eventually (eventually_ge_atTop n)] with b r j t u
  intro A S y i e s K m₁ k v w
  have d := r n u A S y i e s K v w
  have z : 4/ε < (s.card:ℝ) := c.trans_le (by exact_mod_cast m₁)
  have o := (div_lt_iff₀ q).mp z
  have l : (0:ℝ) < s.card := lt_trans (by positivity) z
  have x : 4*s.card*(K:ℝ)^2*M.lossReading b n 1 ≤
      (s.card:ℝ)*ε*M.reading b n/2 := by
    calc
      _ = 4*s.card*((K:ℝ)^2*M.lossReading b n 1) := mul_assoc _ _ _
      _ ≤ 4*s.card*(D * stamp n * M.lossReading b n 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (j n u 1).1) (by positivity)
      _ ≤ 4*s.card*(D * (ε/(8*D) * M.reading b n)) := by
        rw [mul_assoc D]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.le p.le) (by positivity)
      _ = _ := by field_simp; ring
  apply le_of_mul_le_mul_left _ l
  linarith only [d,x,mul_le_mul_of_nonneg_right o.le (M.nonnegative b n)]

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.regional_bound
#print axioms WilsonPublicCheck.MatchedModel.diffuse_of_no_gap
