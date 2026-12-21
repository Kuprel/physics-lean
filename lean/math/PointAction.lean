import math.PointApprox

/-!
# Changing a physical state's spectral distribution

A positive spectral multiplier acts linearly and continuously. Each Borel
set sees the square of the multiplier times the initial probability.
-/
namespace Theory.PointSpectrum
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory WilsonSpectrum
open scoped InnerProductSpace Classical

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : Resolution X H} {s t : Set X} {μ : Measure X}

theorem Valid.total (d : Valid P) (v : H) : (P.diag v).real univ = ‖v‖^2 := by
  apply Complex.ofReal_injective
  rw [P.eval MeasurableSet.univ,d.full,ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem Valid.restriction (d : Valid P) (w : Weight X) (v : H) (b : MeasurableSet s) :
    (P.diag (d.apply w v)).real s = ∫ x in s, (w.val x)^2 ∂P.diag v := by
  let := d.finite v
  apply Complex.ofReal_injective
  rw [P.eval b]
  have a := d.tends w v
  have e := a.inner (𝕜:=ℂ) (((P.proj s).continuous.tendsto _).comp a)
  have z := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (w.pairs (μ:=(P.diag v).restrict s) (tendsto_id : Tendsto (@id ℕ) atTop atTop) tendsto_id)
  exact tendsto_nhds_unique e (z.congr fun n => (pairing d b v (w.step n) (w.step n)).symm)

theorem Valid.law (d : Valid P) (w : Weight X) (v : H) :
    P.diag (d.apply w v) = (P.diag v).withDensity fun x => ENNReal.ofReal ((w.val x)^2) := by
  let := d.finite v
  let := d.finite (d.apply w v)
  ext s b
  have j : Integrable (fun x => (w.val x)^2) ((P.diag v).restrict s) := by
    refine (integrable_const (1:ℝ)).mono' (w.meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (w.mem x).1 (w.mem x).2
  rw [withDensity_apply _ b,← ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun _ => sq_nonneg _),← d.restriction w _ b,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Valid.integral (d : Valid P) (w : Weight X) (v : H) :
    ‖d.apply w v‖^2 = ∫ x, (w.val x)^2 ∂P.diag v := by
  rw [← d.total,d.restriction _ _ MeasurableSet.univ,Measure.restrict_univ]

theorem Valid.sub (d : Valid P) (w : Weight X) (u v : H) :
    d.apply w (u - v) = d.apply w u - d.apply w v := by
  exact tendsto_nhds_unique (d.tends w _) (((d.tends w u).sub (d.tends w v)).congr
    (fun n => (map_sub (action P (w.step n)) u v).symm))

theorem Valid.contract (d : Valid P) (w : Weight X) (v : H) :
    ‖d.apply w v‖ ≤ ‖v‖ := by
  let := d.finite v
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [d.integral,← d.total]
  calc
    _ ≤ ∫ _x, (1:ℝ) ∂P.diag v := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      exact ae_of_all _ fun x => pow_le_one₀ (w.mem x).1 (w.mem x).2
    _ = _ := by rw [integral_const,smul_eq_mul,mul_one]

theorem Valid.continuous (d : Valid P) (w : Weight X) :
    Continuous (d.apply w) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul,d.sub] using d.contract w (u-v)

end
end Theory.PointSpectrum
