import math.ShellDecay
import math.DiracPackets

/-!
# The one-particle equations as tempered distributions

An arbitrary L² amplitude need not have a point value in spacetime.
Transform a Schwartz test function, restrict it to the mass shell and
pair in L². This order keeps all unbounded momentum multipliers on
the test function, including for the second derivative.
-/

namespace Theory.WeakWaves

open MeasureTheory ShellDecay Wigner Complex Matrix DiracPackets
open FourierTransform LineDeriv
open scoped ENNReal SchwartzMap RealInnerProductSpace
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)} (h : Integrable weight μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem preserving (μ : Measure (Shell m)) : MeasurePreserving freq μ (μ.map freq) :=
  ⟨freq_cont.measurable, rfl⟩

include h in
theorem on_shell_L2 (φ : 𝓢(E, ℂ)) : MemLp (fun q => φ (freq q)) 2 μ := by
  let _ := growth h
  exact (φ.memLp 2 two_ne_zero (μ.map freq)).comp_measurePreserving (preserving μ)

include h in
theorem pair_integrable (a : Lp V 2 μ) (φ : 𝓢(E, ℂ)) :
    Integrable (fun q => φ (freq q) • a q) μ :=
  memLp_one_iff_integrable.mp ((on_shell_L2 h φ).smul (Lp.memLp a))

def restrict (h : Integrable weight μ) : 𝓢(E, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  letI := growth h
  (Lp.compMeasurePreservingₗᵢ ℂ freq (preserving μ)).toContinuousLinearMap.comp
    (SchwartzMap.toLpCLM ℂ ℂ 2 (μ.map freq))

theorem restriction (φ : 𝓢(E, ℂ)) :
    ⇑(restrict h φ) =ᵐ[μ] (fun q => φ (freq q)) := by
  let _ := growth h
  exact (Lp.coeFn_compMeasurePreserving (φ.toLp 2 (μ.map freq)) (preserving μ)).trans
    ((preserving μ).quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp two_ne_zero (μ.map freq)))

variable [CompleteSpace V]

open ContinuousLinearMap in
def spectrum (h : Integrable weight μ) (a : Lp V 2 μ) : 𝓢'(E, V) :=
  toPointwiseConvergenceCLM _ _ _ _ <|
    (lsmul ℂ ℂ).flip.lpPairing μ 2 2 a ∘L restrict h

def wave (h : Integrable weight μ) (a : Lp V 2 μ) : 𝓢'(E, V) := 𝓕 (spectrum h a)

open ContinuousLinearMap in
theorem value (a : Lp V 2 μ) (φ : 𝓢(E, ℂ)) :
    wave h a φ = ∫ q, 𝓕 φ (freq q) • a q ∂μ := by
  change ((lsmul ℂ ℂ).flip.lpPairing μ 2 2 a) (restrict h (𝓕 φ)) = _
  rw [lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [restriction h (𝓕 φ)] with q hq
  rw [hq]
  rfl

def D (i : Fin 4) (φ : 𝓢(E, ℂ)) := -lineDerivOp (direction i) φ

theorem multiplier (φ : 𝓢(E, ℂ)) (q : Shell m) (i : Fin 4) :
    𝓕 (D i φ) (freq q) = (q.momentum i : ℂ) * I * 𝓕 φ (freq q) := by
  have ht : (inner ℝ · (direction i)).HasTemperateGrowth := by fun_prop
  rw [D, FourierTransform.fourier_neg, SchwartzMap.fourier_lineDerivOp_eq, _root_.neg_apply,
    _root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
    Complex.real_smul, smul_eq_mul]
  rw [← dual q i]
  push_cast
  ring

omit [CompleteSpace V] in
def partialD (i : Fin 4) (u : 𝓢'(E, V)) : 𝓢'(E, V) := lineDerivOp (direction i) u

theorem kg (a : Lp V 2 μ) :
    let ψ := wave h a
    partialD 0 (partialD 0 ψ) =
      partialD 1 (partialD 1 ψ) + partialD 2 (partialD 2 ψ) +
      partialD 3 (partialD 3 ψ) - (m : ℂ) ^ 2 • ψ := by
  ext φ
  change wave h a (D 0 (D 0 φ)) = wave h a (D 1 (D 1 φ)) + wave h a (D 2 (D 2 φ)) +
    wave h a (D 3 (D 3 φ)) - (m : ℂ) ^ 2 • wave h a φ
  rw [← map_add, ← map_add, ← map_smul, ← map_sub, value, value]
  apply integral_congr_ae
  filter_upwards with q
  congr 1
  have e := congrArg (fun r : ℝ => (r : ℂ)) (ParticleWaves.dispersion q)
  push_cast at e
  simp only [sub_eq_add_neg, FourierTransform.fourier_neg, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, _root_.neg_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, multiplier]
  linear_combination (𝓕 φ (freq q) * I ^ 2) * e + ((m : ℂ) ^ 2 * 𝓕 φ (freq q)) * I_mul_I

/-- A polarized L² spinor solves the first-order equation against
every Schwartz test, with the raised time derivative −∂ₜ. -/
theorem dirac (a : Lp Spinor 2 μ) (ha : ∀ᵐ q ∂μ, ∃ b, polarize q b = a q)
    (φ : 𝓢(E, ℂ)) :
    ∑ i, Soft.gam i *ᵥ partialD i (wave h a) φ = -(m : ℂ) • wave h a φ := by
  let T (i : Fin 4) : Spinor →L[ℂ] Spinor := (Soft.gam i).toLin'.toContinuousLinearMap
  have hi (i) := pair_integrable h a (𝓕 (D i φ))
  have pass (i) := (T i).integral_comp_comm (hi i)
  change (∑ i, T i (wave h a (D i φ))) = _
  simp_rw [value, ← pass]
  rw [← integral_finsetSum _ (fun i _ => (T i).integrable_comp (hi i)), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ha] with q hq
  calc
    _ = (𝓕 φ (freq q) * I) • (Soft.slash Soft.gam q.momentum *ᵥ a q) := by
      rw [Soft.slash, sum_mulVec, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change Soft.gam i *ᵥ (𝓕 (D i φ) (freq q) • a q) = _
      rw [QED.real_smul_matrix, smul_mulVec, mulVec_smul, multiplier]
      module
    _ = _ := by
      rw [(all_polarizations q (a q)).1 hq]
      simp only [smul_smul]
      congr 1
      linear_combination (𝓕 φ (freq q) * m) * I_mul_I

end
end Theory.WeakWaves
