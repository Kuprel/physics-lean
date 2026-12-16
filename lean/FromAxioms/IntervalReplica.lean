import FromAxioms.TwistWeights
import FromAxioms.ReplicaMoments

/-!
# From the integer twist construction to the thermal interval entropy

The spectral representation is assumed only at integer replica number.
All real orders above one follow by approximation on [0,1]. The
normalization here fixes the universal part of the interval entropy.
-/
namespace FromAxioms.TwistWeights
open MeasureTheory Filter Real Set Topology ThermalInterval ReplicaAverages
noncomputable section
variable {c β ℓ ε : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

structure IntegerData (μ : Measure ℝ) (c β ℓ ε : ℝ) : Prop where
  support : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1
  sheets : ∀ k : ℕ, ∃ F H, Ward c ε (k+1) H F ∧
    (∫ x, x^k ∂μ) = exp (Ward.cylinderLog F H β ℓ)

theorem spectral (D : IntegerData μ c β ℓ ε) (hc : 0 ≤ c) (hb : 0 < β) (hl : 0 < ℓ)
    (he : 0 < ε) (cut : ε ≤ span β ℓ) {n : ℝ} (hn : 1 ≤ n) :
    log (∫ x, x^(n-1) ∂μ) = logMoment c β ℓ ε n := by
  let A := c/6 * log (span β ℓ / ε)
  have ha : 0 ≤ A := mul_nonneg (by positivity) (log_nonneg ((one_le_div he).mpr cut))
  have eq (q : ℝ) : moment A q = exp (logMoment c β ℓ ε (q+1)) := by
    unfold moment A logMoment
    congr 1
    ring
  have hs (k : ℕ) : (∫ x, x^k ∂μ) = moment A k := by
    obtain ⟨F,H,w,h⟩ := D.sheets k
    rw [h,w.cylinder he (by positivity) hb hl,eq]
  rw [continuation ha D.support hs (sub_nonneg.mpr hn),eq,sub_add_cancel,log_exp]

theorem entropy_limit (D : IntegerData μ c β ℓ ε) (hc : 0 ≤ c) (hb : 0 < β) (hl : 0 < ℓ)
    (he : 0 < ε) (cut : ε ≤ span β ℓ) :
    Tendsto (fun n : ℝ => log (∫ x, x^(n-1) ∂μ) / (1-n)) (𝓝[>] 1)
      (𝓝 (c/3 * log (β/(π*ε)*sinh (π*ℓ/β)))) := by
  refine ((ThermalInterval.replica c β ℓ ε).mono_left (nhdsGT_le_nhdsNE 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n hn
  rw [spectral D hc hb hl he cut (mem_Ioi.mp hn).le]
end
end FromAxioms.TwistWeights
