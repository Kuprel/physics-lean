import FromAxioms.BeamFlux

/-!
# Ordered and unordered final states

The outgoing measure is a product of normalized mass-shell measures
from `Optical.Channel`. Express it in coordinates (total four-momentum,
remaining final variables). The Jacobian in such a chart depends on
the process. An ordering of each indistinguishable species picks a
single representative except on a null set.
-/
namespace FromAxioms.PacketScattering
noncomputable section
open Real Set Filter MeasureTheory Topology
open scoped InnerProductSpace FourierTransform
open Optical

/-- One ordered sector has 1/n! of the weight when permutations
preserve the labelled measure and the squared amplitude. -/
theorem sector {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (perm : Equiv.Perm (Fin n) → X ≃ᵐ X)
    (hm : ∀ σ, MeasurePreserving (perm σ) μ μ)
    {s : Set X} (hs : MeasurableSet s)
    (hu : ∀ᵐ x ∂μ, ∃! σ, perm σ x ∈ s)
    {f : X → ℝ} (hf : Integrable f μ) (hi : ∀ σ x, f (perm σ x) = f x) :
    (∫ x in s, f x ∂μ) = 1/(n.factorial : ℝ) * ∫ x, f x ∂μ := by
  classical
  let g := fun σ x => s.indicator f (perm σ x)
  have hg (σ) : Integrable (g σ) μ :=
    (hm σ).integrable_comp_of_integrable (hf.indicator hs)
  have he (σ) : (∫ x, g σ x ∂μ) = ∫ x in s, f x ∂μ := by
    rw [← integral_indicator hs]
    exact (hm σ).integral_comp' (s.indicator f)
  have h : (∫ x, f x ∂μ) = (n.factorial : ℝ) * ∫ x in s, f x ∂μ := by
    calc
      _ = ∫ x, ∑ σ, g σ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        obtain ⟨σ,hσ,hσ'⟩ := hx
        rw [Finset.sum_eq_single σ]
        · exact ((indicator_of_mem hσ f).trans (hi σ x)).symm
        · exact fun τ _ hτ => indicator_of_notMem (fun h => hτ (hσ' τ h)) _
        · simp
      _ = _ := by
        rw [integral_finsetSum _ (fun σ _ => hg σ)]
        simp [he,Fintype.card_perm]
  rw [h,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

/-- Disintegration data for a labelled final channel. The density
does not include the (2π)⁴ in the scattering kernel. -/
structure Coordinates (C : Channel) (Y : Type) [MeasurableSpace Y] (ν : Measure Y) where
  momentum : C.X → Four
  state : Four → Y → C.X
  jac : Four → Y → ℝ
  nonneg : ∀ P y, 0 ≤ jac P y
  conserved : ∀ P y, jac P y ≠ 0 → momentum (state P y) = P
  formula : ∀ f : C.X → ℝ, Integrable f C.μ →
    (∫ x, f x ∂C.μ) = ∫ P, ∫ y, jac P y * f (state P y) ∂ν

variable {C : Channel} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

theorem identical (c : Coordinates C Y ν) (n : ℕ) (f : C.X → ℝ) (hf : Integrable f C.μ) :
    (∫ x, f x ∂(C.identical n).μ) =
      ∫ P, ∫ y, (c.jac P y / n.factorial) * f (c.state P y) ∂ν := by
  change (∫ x, f x ∂(ENNReal.ofReal (1 / (n.factorial:ℝ)) • C.μ)) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,c.formula f hf,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with P
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring


end
end FromAxioms.PacketScattering
