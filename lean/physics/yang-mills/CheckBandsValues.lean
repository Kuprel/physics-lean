import CheckBands
import CheckRegionsValues

/-!
# Diffusion inside Wilson slabs with no restriction on the other directions

A region can be any subset of a slab, even one chosen separately for
each volume and cutoff. Its interior consists of links all of whose
incident plaquettes remain in the region.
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

/-- Uniformly over all three directions, slab locations and subsets,
and over all sufficiently large cutoffs in each sufficiently large volume. -/
theorem bands_of_no_gap (h : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε D : ℝ} (a : 0 < ε) (p : 0 < D) :
    ∀ᶠ n in atTop, ∀ᶠ b in latticeLimit, ∀ S : M.Area b, M.Narrow b n D S →
      M.interiorGain b n S ≤ ε * M.reading b n := by
  obtain ⟨m,c⟩ := M.diffuse_of_no_gap h a
  have f : 0 < ((m:ℝ)+1)^2*D := by positivity
  filter_upwards [c _ f] with n y
  filter_upwards [y,M.enough_period n m D] with b z r
  rintro S ⟨i,e,u,L,k,t,v⟩
  have d := Spatial.band_packing (M.oneStep_coord b e) (r L t) v
  have w : M.Compatible b (Spatial.core S) S := Spatial.core_ratio _ _ S
  apply z _ _ w i e (Spatial.places m L) (m*L) (Spatial.places_card m k).ge _
    (fun _ => Spatial.places_le) d
  rw [Nat.cast_mul,mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2)
    t (sq_nonneg _) (by positivity)

theorem gap_of_interior (w : M.InteriorTest) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  by_contra k
  obtain ⟨ε,D,a,p,v⟩ := w
  obtain ⟨n,g,r⟩ := (v.and_eventually (M.bands_of_no_gap k a p)).exists
  obtain ⟨b,⟨S,j,l⟩,q⟩ := (g.and_eventually r).exists
  exact l.not_ge (q S j)

end MatchedModel

theorem matched_of_interior (h : ∀ G, ∃ M : MatchedModel G, M.InteriorTest) : MatchedGap :=
  matched_gap_iff.mpr fun G => by
    obtain ⟨M,w⟩ := h G
    exact ⟨M,M.gap_of_interior w⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.bands_of_no_gap
#print axioms WilsonPublicCheck.MatchedModel.gap_of_interior
#print axioms WilsonPublicCheck.matched_of_interior
