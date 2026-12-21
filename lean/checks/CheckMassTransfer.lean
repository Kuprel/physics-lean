import math.AdjointLimit
import math.SmearedTail
import CheckMassRate

/-!
# A single calibrated adjoint probe and the matched Wilson Hamiltonian

This file uses the public Wilson definitions. The link required here is
a positive forward time average of the axial energy pair in the same
refinement, up to a disconnected constant. The theorem is conditional
on that comparison and the massive adjoint limit. It applies separately
to the groups so realized.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory Theory.AdjointLimit Theory.MassLaplace MeasureTheory Filter Set Topology YangMills

variable {G : {g : GaugeGroup // g.IsSimple}}

namespace MatchedModel

theorem rate_of_smearing (M : MatchedModel G) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a C δ : ℝ} (d : 0 < δ)
    (h : ∀ᶠ t in atTop,
      |SmearedTail.average ν M.energyPair t - a| ≤ C * Real.exp (-δ*t)) :
    a = M.plateau ∧ δ ≤ M.energyRate := by
  have m : SmearedTail.Decreases M.energyPair M.plateau := ⟨M.energy_anti,M.plateau_limit⟩
  obtain ⟨e,K,k⟩ := SmearedTail.recover ν m d h
  refine ⟨e,(M.radialData.criterion d).mpr ⟨K,Eventually.frequently ?_⟩⟩
  filter_upwards [k,eventually_gt_atTop 0] with t b p
  rw [M.radial_excess p]
  exact b

theorem smeared_gap (M : MatchedModel G) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a C δ : ℝ} (d : 0 < δ)
    (h : ∀ᶠ t in atTop,
      |SmearedTail.average ν M.energyPair t - a| ≤ C * Real.exp (-δ*t)) :
    Disjoint M.spectrum (Ioo 0 (δ/8000000)) :=
  M.data.energy_gap d ((M.fast_iff d).mpr (M.rate_of_smearing ν d h).2)

end MatchedModel

variable {P B Test Pair : ℕ → Type*}
  {mass : ∀ N, B N → ℝ}
  {pureRead : ∀ N, P N → Test N → ℂ} {heavyRead : ∀ N, B N → Test N → ℂ}
  {corr : ∀ N, B N → Pair N → ℝ → ℂ}

theorem matched_adjoint_gap (L : Readout heavyRead corr)
    (h : UnsolvedTargets.massiveAdjointDecoupling mass pureRead heavyRead corr)
    (N : ℕ) (hN : 2 ≤ N) (model : P N → MatchedModel G)
    (link : ∀ p, ∃ w : Pair N, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∃ a : ℝ,
      ∀ᶠ t in atTop, (L.limit N p pureRead w t).re =
        SmearedTail.average ν (model p).energyPair t - a) :
    ∃ p : P N, 0 ∈ (model p).spectrum ∧ (model p).spectrum ⊆ Ici 0 ∧
      (∃ e ∈ (model p).spectrum, 0 < e) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (model p).spectrum (Ioo 0 Δ) := by
  obtain ⟨p,_,_,_,δ,d,q⟩ := transfer L h N hN
  obtain ⟨w,ν,i,a,e⟩ := link p
  obtain ⟨C,t₀,_,_,g⟩ := q w
  obtain ⟨_,_,_,_,_,z,s,b⟩ := (model p).properties
  refine ⟨p,z,s,b,δ/8000000,by positivity,(model p).smeared_gap ν (a := a) (C := C) d ?_⟩
  filter_upwards [e,eventually_ge_atTop t₀] with t ht u
  rw [← ht]
  exact (Complex.abs_re_le_norm _).trans (g _ u)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.rate_of_smearing
#print axioms WilsonPublicCheck.MatchedModel.smeared_gap
#print axioms WilsonPublicCheck.matched_adjoint_gap
