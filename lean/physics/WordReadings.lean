import math.WordReadings
import physics.ConnectedSpectrum
import physics.ObserverReadings

namespace Theory.WordReadings
noncomputable section
open MeasureTheory Filter Topology SpinFrame TranslationAlgebra FourierTransform
  WightmanDomain GramCompletion ConnectedSpectrum Axioms
open scoped SchwartzMap RealInnerProductSpace

open FutureSpectrum

variable {T : Type*} [MulAction Shift T] {w : Moments T}

variable {M : Model w.core} (D : Motion M Shift)
    (h : ∀ l r : List T, Continuous (fun g : Shift => w.W (l ++ r.map (g • ·))))

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ}

theorem support_of_trials (μ : Measure Four) [IsFiniteMeasure μ]
    (bound : A24 s) {P : ℝ → ℕ → ℝ → Prop}
    (trials : A25 s vac (samples μ) P) :
    ∀ᵐ p ∂μ, p ∈ cone := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
  apply (dual p).mpr
  intro v hv
  by_contra! hn
  obtain ⟨r,hr,neg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((energy v).continuous.continuousAt.eventually (gt_mem_nhds hn))
  have hm := (Measure.mem_support_iff_forall p).mp hp _ (Metric.closedBall_mem_nhds p hr)
  have ht : ∀ q ∈ Metric.closedBall p r, 0 < - energy v q :=
    fun q hq => neg_pos.mpr (neg hq)
  have pos : 0 < ∫ q in Metric.closedBall p r, - energy v q ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_closedBall).mono fun q hq => (ht q hq).le)
      ((energy v).continuous.neg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
    exact lt_of_lt_of_le hm (measure_mono fun q hq => ⟨(ht q hq).ne',hq⟩)
  rw [integral_neg] at pos
  exact (neg_pos.mp pos).not_ge (ObserverReadings.nonnegative bound trials _
    ⟨v,hv,_,isCompact_closedBall p r,rfl⟩)

theorem measured (bound : A24 s) {P : List T → ℝ → ℕ → ℝ → Prop}
    (trials : ∀ l, A25 s vac (samples (diagonal D h l)) (P l)) :
    distributional w ∧ WordSupport w := by
  have test := of_diagonal D h fun l => support_of_trials _ bound (trials l)
  exact ⟨test,word_support test⟩
end
end Theory.WordReadings
