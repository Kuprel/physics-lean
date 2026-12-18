import math.CountableSectors
import physics.SectorContinuity
import physics.ObservableReconstruction

open Theory.OperationalProperties

namespace Theory.CountableSectors
noncomputable section
open Set Axioms Symmetries Reconstruction
open scoped NNReal

variable {V G I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V)) {S : Set V}

variable [FiniteDimensional ℝ V] (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S)
  (label : V → I) (a10 : ClosedControls ρ) (moveInSector : Sectorwise ρ S label)
  (few : (label '' S.extremePoints ℝ).Countable)

include shape stable a10 moveInSector few in
theorem transitive (connected : IsPreconnected (S.extremePoints ℝ))
    (x : V) (hx : x ∈ S.extremePoints ℝ) (z : V) (hz : z ∈ S.extremePoints ℝ) :
    ∃ g, ρ g x = z := by
  have inv := ObservableReconstruction.invariant ρ stable
  let _ := ObservableControls.compact ρ inv shape a10
  have compact := isCompact_iff_compactSpace.mpr
    (ObservableControls.identification ρ inv).symm.compactSpace
  obtain ⟨d,cont,best⟩ := minimum ρ compact z
  have le (u) (hu : u ∈ S.extremePoints ℝ) (v) (hv : v ∈ S.extremePoints ℝ)
      (eq : label u = label v) : d u ≤ d v := by
    obtain ⟨⟨_,g,rfl⟩,_,move⟩ := moveInSector u hu v hv eq
    obtain ⟨h,eh,_⟩ := best v
    have bound := (best u).choose_spec.2 (h * g)
    rw [map_mul] at bound
    change d u ≤ dist (ρ h (ρ g u)) z at bound
    change ρ g u = v at move
    rwa [move,← eh] at bound
  have small := count_values label few d fun u hu v hv eq =>
    (le u hu v hv eq).antisymm (le v hv u hu eq.symm)
  have eq : d x = d z := small.isTotallyDisconnected _ (Subset.refl _)
    (connected.image d cont.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)
  obtain ⟨g,hg,_⟩ := best x
  have bound := (best z).choose_spec.2 1
  rw [map_one,one_apply_eq_self,dist_self] at bound
  exact ⟨g,dist_le_zero.mp (hg.symm.trans_le (eq.trans_le bound))⟩

include shape stable a10 moveInSector few in
theorem single (connected : IsPreconnected (S.extremePoints ℝ))
    (anchor : ConservedAtOne ρ S label) : ConstantLabel (S.extremePoints ℝ) label := by
  obtain ⟨a,ha,fix⟩ := anchor
  have all (x) (hx : x ∈ S.extremePoints ℝ) : label x = label a := by
    obtain ⟨g,rfl⟩ := transitive ρ shape stable label a10 moveInSector few connected a ha x hx
    exact fix g
  exact fun x hx y hy => (all x hx).trans (all y hy).symm

include shape stable a10 moveInSector few in
/-- A movable pair rules out the disconnected classical bit. -/
theorem from_pair (mix : Convex ℝ S) (yes : BitAxioms.SureYesIsUnique S)
    (anchor : ConservedAtOne ρ S label)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (ne : x ≠ y) (same : label x = label y) : ConstantLabel (S.extremePoints ℝ) label :=
  single ρ shape stable label a10 moveInSector few
    (SectorContinuity.boundary ρ shape mix yes
      (ObservableReconstruction.invariant ρ stable) label moveInSector hx hy ne same) anchor
end
end Theory.CountableSectors
