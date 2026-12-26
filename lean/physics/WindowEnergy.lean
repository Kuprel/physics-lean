import math.SpectralBounds
import math.WindowEnergy
import physics.EnergyTests

namespace Theory.WindowEnergy
noncomputable section
open Set MeasureTheory Axioms

variable {G : Type*} {spectrum : G → Set ℝ}

theorem vacuum_min (spectrumBound : A24 spectrum) (g : G) (vac : ℝ)
    (pair : ∀ x ∈ spectrum g, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ spectrum g, y ≤ 2 * x - vac + δ)
    {x : ℝ} (hx : x ∈ spectrum g) : vac ≤ x := by
  let m := sInf (spectrum g)
  have lower : ∀ y ∈ spectrum g, m ≤ y := fun _ h => csInf_le (spectrumBound g) h
  have improved : (m + vac) / 2 ≤ m := by
    refine le_csInf ⟨_,hx⟩ ?_
    intro z hz
    by_contra! h
    obtain ⟨y,hy,le⟩ := pair z hz ((m + vac) / 2 - z) (sub_pos.mpr h)
    linarith [lower y hy]
  linarith [lower x hx]

open LorentzSpectrum ObserverSpectrum

theorem positivity {μ : Measure Four} (spectrumBound : A24 spectrum) {vac : ℝ}
    (pair : ∀ g, ∀ x ∈ spectrum g, ∀ δ : ℝ, 0 < δ →
      ∃ y ∈ spectrum g, y ≤ 2 * x - vac + δ)
    {gen : ℝ → ℝ → ℝ → ℝ → G} (test : windows μ spectrum vac gen) :
    floorTest μ := by
  intro t v a b ht h K hK
  obtain ⟨x,hx,le⟩ := test t v a b ht h K hK
  exact nonneg_of_le_add_right ((vacuum_min spectrumBound _ vac (pair _) hx).trans le)

/-- A two-level spectrum containing a common vacuum at zero can pass
every single-window comparison and still have a negative energy. -/
theorem negative :
    ∃ μ : Measure Four, ∃ s : ℝ → Set ℝ, A24 s ∧ (∀ t, 0 ∈ s t) ∧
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
    rw [setIntegral_dirac,ite_eq_left (mem_singleton p)] at bad
    norm_num [observed,SpectralBoost.energy,p] at bad
end
end Theory.WindowEnergy
