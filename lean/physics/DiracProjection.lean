import math.DiracProjection

/-!
# The positive-energy Dirac projection on L²

The Clifford factor by itself grows with momentum. Dividing by twice
the energy gives a bounded projection, even arbitrarily close to the tip
of the light cone. Its range consists of exactly the polarized L² data.
-/

namespace Theory.DiracProjection

open MeasureTheory Matrix Complex DiracPackets ShellDecay
open Wigner (Shell)
open Soft (gam slash)
open scoped SchwartzMap
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}

def C : ℝ := ((∑ i, ‖G i‖) + 1) * (‖G 0‖ / 2)

theorem uniform (q : Shell m) (v : Spinor) : ‖project q v‖ ≤ C * ‖v‖ := by
  apply (bound q _).trans
  rw [C, mul_assoc, norm_smul, norm_inv, norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos q.energy_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := q.energy_pos
  have h : ‖gam 0 *ᵥ v‖ ≤ ‖G 0‖ * ‖v‖ := (G 0).le_opNorm v
  field_simp
  exact h

theorem square_integrable (a : Lp Spinor 2 μ) :
    MemLp (fun q => project q (a q)) 2 μ := by
  let _ := (BorelFrames.embedding m).metrizableSpace
  have hs : AEStronglyMeasurable (fun q => (q, a q)) μ :=
    continuous_id.aestronglyMeasurable.prodMk (Lp.memLp a).aestronglyMeasurable
  have hp := (@continuous m).comp_aestronglyMeasurable hs
  exact (Lp.memLp a).of_le_mul (c := C) hp
    (Filter.Eventually.of_forall fun q => uniform q (a q))

def positive (a : Lp Spinor 2 μ) : Lp Spinor 2 μ := (square_integrable a).toLp _

theorem polarized (a : Lp Spinor 2 μ) : ∀ᵐ q ∂μ, ∃ b, polarize q b = positive a q := by
  filter_upwards [(square_integrable a).coeFn_toLp] with q hq
  change positive a q = project q (a q) at hq
  exact ⟨_, hq.symm⟩

theorem fixed_iff (a : Lp Spinor 2 μ) :
    positive a = a ↔ ∀ᵐ q ∂μ, ∃ b, polarize q b = a q := by
  constructor
  · intro e
    simpa only [e] using polarized a
  intro ha
  apply Lp.ext
  filter_upwards [(square_integrable a).coeFn_toLp, ha] with q hq h
  exact hq.trans (project_fix q (a q) ((all_polarizations q _).1 h))

theorem idempotent (a : Lp Spinor 2 μ) : positive (positive a) = positive a :=
  (fixed_iff _).2 (polarized a)

/-- Arbitrary L² spinor input, including both invariant shell measures
via `massive_weight` and `light_weight`. -/
theorem dirac (h : Integrable weight μ) (a : Lp Spinor 2 μ) (φ : 𝓢(E, ℂ)) :
    let ψ := WeakWaves.wave h (positive a)
    ∑ i, gam i *ᵥ WeakWaves.partialD i ψ φ = -(m : ℂ) • ψ φ :=
  WeakWaves.dirac h (positive a) (polarized a) φ

/-- For regular data the projected distribution comes from the ordinary
Dirac wave constructed from the same input. -/
theorem classical [SFinite μ] (h : Integrable weight μ) {u : Shell m → Spinor}
    (hu : ContinuumWave.Regular u) :
    let ψ := ContinuumWave.field μ (fun q => project q (u q))
    Dirac m ψ ∧ ∃ a : Lp Spinor 2 μ, ⇑a =ᵐ[μ] u ∧
      ∀ φ : 𝓢(E, ℂ), WeakWaves.wave h (positive a) φ = ∫ x : E, φ x • ψ x.ofLp := by
  let _ := compact_finite h
  have h₂ : MemLp u 2 μ := hu.cont.memLp_of_hasCompactSupport hu.support
  have hr := regular hu
  refine ⟨ContinuumWave.dirac μ hr (fun q => ⟨_, rfl⟩), h₂.toLp u, h₂.coeFn_toLp,
    WavePairing.consistent h _ ?_ (hr.cont.integrable_of_hasCompactSupport hr.support)⟩
  filter_upwards [(square_integrable (h₂.toLp u)).coeFn_toLp, h₂.coeFn_toLp] with q hq hq'
  exact hq.trans (congrArg (project q) hq')

end
end Theory.DiracProjection
