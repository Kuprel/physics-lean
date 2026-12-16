import FromAxioms.EnergyTests
import FromAxioms.ObserverSpectrum

/-!
# The energy origin of a filtered state

A22 supplies a floor for each generator. To locate it, it suffices to
be able to prepare a second copy of any state with no positive
interaction cost. The infimum argument also works with arbitrarily
small positive errors, without eigenvectors at the infimum.
-/
namespace FromAxioms.WindowEnergy
noncomputable section
open Set MeasureTheory SourceNode

variable {G : Type*} {spectrum : G → Set ℝ}

theorem vacuum_min (a22 : A22 spectrum) (g : G) (vac : ℝ)
    (pair : ∀ x ∈ spectrum g, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ spectrum g, y ≤ 2 * x - vac + δ)
    {x : ℝ} (hx : x ∈ spectrum g) : vac ≤ x := by
  let m := sInf (spectrum g)
  have lower : ∀ y ∈ spectrum g, m ≤ y := fun _ h => csInf_le (a22 g) h
  have improved : (m + vac) / 2 ≤ m := by
    refine le_csInf ⟨_,hx⟩ ?_
    intro z hz
    by_contra! h
    obtain ⟨y,hy,le⟩ := pair z hz ((m + vac) / 2 - z) (sub_pos.mpr h)
    linarith [lower y hy]
  linarith [lower x hx]


open LorentzSpectrum ObserverSpectrum

/-- Each window is compared once with an attainable energy, using the
same vacuum for all directions. Pairing concerns the energy spectrum
alone and is independent of the filtering procedure. -/
def windows (μ : Measure Four) (s : G → Set ℝ) (vac : ℝ)
    (gen : ℝ → ℝ → ℝ → ℝ → G) : Prop :=
  ∀ t v a b, 0 < t → v^2 + a^2 + b^2 < t^2 →
    ∀ K : Set Four, IsCompact K →
      ∃ x ∈ s (gen t v a b), x ≤ vac + ∫ p in K, observed t v a b p ∂μ

theorem positivity {μ : Measure Four} (a22 : A22 spectrum) {vac : ℝ}
    (pair : ∀ g, ∀ x ∈ spectrum g, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ spectrum g, y ≤ 2 * x - vac + δ)
    {gen : ℝ → ℝ → ℝ → ℝ → G} (test : windows μ spectrum vac gen) :
    floorTest μ := by
  intro t v a b ht h K hK
  obtain ⟨x,hx,le⟩ := test t v a b ht h K hK
  exact nonneg_of_le_add_right ((vacuum_min a22 _ vac (pair _) hx).trans le)

/-- A two-level spectrum containing a common vacuum at zero can pass
every single-window comparison and still have a negative energy. -/
theorem negative :
    ∃ μ : Measure Four, ∃ s : ℝ → Set ℝ, A22 s ∧ (∀ t, 0 ∈ s t) ∧
      windows μ s 0 (fun t _ _ _ => t) ∧ ¬floorTest μ := by
  classical
  let p : Four := ((-1/2,-1/2),(0,0))
  refine ⟨Measure.dirac p,fun t => {0,-t},fun t => ?_,fun _ => by simp,?_,?_⟩
  · exact (Set.finite_singleton (-t)).insert 0 |>.bddBelow
  · intro t v a b _ _ K _
    rw [setIntegral_dirac, zero_add]
    split
    · exact ⟨-t,by simp,by simp [observed,SpectralBoost.energy,p]⟩
    · exact ⟨0,by simp,le_rfl⟩
  · intro h
    have bad := h 1 0 0 0 one_pos (by norm_num) {p} isCompact_singleton
    rw [setIntegral_dirac,if_pos (mem_singleton p)] at bad
    norm_num [observed,SpectralBoost.energy,p] at bad

end
end FromAxioms.WindowEnergy
