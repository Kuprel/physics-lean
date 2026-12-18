import math.RecordSignals

/-!
# Negative cosmological constant and the AdS boundary problem

Compute the unique cosmological constant of the smooth metric. On the
three-dimensional Bondi chart prescribe two smooth profiles, with no
differential equation as input. Construct the vacuum metric, prove
uniqueness among subleading solutions and identify the two propagation
directions in the distance and clock units of a signal experiment.
-/

namespace Theory.AdSReadings
noncomputable section
open Curvature AntiDeSitter
variable {d : ℕ} {L : ℝ}

def equation (d : ℕ) (L Λ : ℝ) : Prop :=
  einstein (smoothD (d+1)) (leviCivita (smoothD (d+1)) (ads d L) (adsInv d L))
    (ads d L) (adsInv d L) + Λ • ads d L = 0

theorem equation_iff (d : ℕ) (hL : L ≠ 0) (Λ : ℝ) :
    equation d L Λ ↔ Λ = cosmological d L := by
  have solution := smooth_ads_einstein d hL
  have ne : ads d L ≠ 0 := by
    intro hz
    have hi := smooth_inverse d hL
    rw [hz, zero_mul] at hi
    exact zero_ne_one hi
  constructor
  · intro h
    apply smul_left_injective ℝ ne
    exact add_left_cancel (h.trans solution.symm)
  · rintro rfl
    exact solution

/-- Spacetime dimension at least three is necessary for the sign. -/
theorem negative_iff (d : ℕ) (hL : L ≠ 0) :
    (∃! Λ, Λ < 0 ∧ equation d L Λ) ↔ 2 ≤ d := by
  constructor
  · rintro ⟨Λ,⟨hneg,eq⟩,_⟩
    rw [(equation_iff d hL _).mp eq] at hneg
    by_contra h
    interval_cases d <;> norm_num [cosmological] at *
  · intro hd
    exact ⟨_, ⟨cosmological_neg hd hL, smooth_ads_einstein d hL⟩,
      fun Λ h => (equation_iff d hL Λ).mp h.2⟩

theorem ads_einstein_equation (hd : 2 ≤ d) (hL : 0 < L) :
    cosmological d L < 0 ∧ equation d L (cosmological d L) ∧
      ∀ Λ, equation d L Λ → Λ = cosmological d L :=
  ⟨cosmological_neg hd hL.ne', smooth_ads_einstein d hL.ne',
    fun Λ => (equation_iff d hL.ne' Λ).mp⟩

open AdSBoundary
abbrev Coeff := AdSBoundary.Field × AdSBoundary.Field

theorem bondi_vacuum (hL : 0 < L) (F : Profile × Profile) :
    -1/L^2 < 0 ∧ equation 2 L (-1/L^2) ∧
    AdSGravity.Vacuum BTZ.radius BTZ.reciprocal (reconstruct F).1 (reconstruct F).2 D L ∧
    Subleading (reconstruct F).1 ∧ Subleading (reconstruct F).2 := by
  have eq : -1/L^2 = cosmological 2 L := by unfold cosmological; norm_num; ring
  obtain ⟨neg,vac,_⟩ := ads_einstein_equation (d := 2) le_rfl hL
  rw [← eq] at neg vac
  exact ⟨neg, vac, solution_reconstruct hL.ne' F⟩

/-- Existence and uniqueness from boundary data, with the equation
on the output of the reconstruction. -/
theorem unique_metric (hL : 0 < L) (F : Profile × Profile) :
    ∃! s : Coeff, Solution L s.1 s.2 ∧ readout s = F := by
  refine ⟨reconstruct F, ⟨(bondi_vacuum hL F).2.2, readout_reconstruct F⟩, ?_⟩
  rintro s ⟨hs,hs'⟩
  rw [← hs']
  exact (reconstruct_readout hL.ne' ⟨s,hs⟩).symm

/-- Evaluate in boundary coordinates, writing space in units of
light travel time. The two observable combinations are constant
along opposite null directions. -/
theorem propagate (hL : 0 < L) (F : Profile × Profile) {c : ℝ} (hc : 0 < c)
    (t x r u : ℝ) :
    let s := reconstruct F
    value (s.1 + s.2) ![t+u,r,(x-c*u)/c] = F.1.val (t + x/c) ∧
    value (s.1 - s.2) ![t+u,r,(x+c*u)/c] = F.2.val (t - x/c) := by
  let s : Solutions L := ⟨reconstruct F, (bondi_vacuum hL F).2.2⟩
  have plus := (solution_values hL.ne' s (t+u) r ((x-c*u)/c)).1
  have minus := (solution_values hL.ne' s (t+u) r ((x+c*u)/c)).2
  have eq : correspondence hL.ne' s = F := readout_reconstruct F
  rw [eq, show t+u+(x-c*u)/c = t+x/c by field_simp; ring] at plus
  rw [eq, show t+u-(x+c*u)/c = t-x/c by field_simp; ring] at minus
  exact ⟨plus, minus⟩
end
end Theory.AdSReadings
