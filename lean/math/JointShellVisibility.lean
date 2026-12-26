import math.JointShellComparison

/-!
# Seeing the trace in every higher energy window

If an interval of positive length reaches above a trace mass, the
energy density carries that mass somewhere in this same interval.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D B A : Data X} {L : ℝ}

variable {μ : Measure ℝ} {F : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}

theorem shell_strict (p : MassUV.Law F μ) :
    ∀ᵐ y ∂shells μ, 0 ≤ y.1 ∧ y.1 < y.2 := by
  refine (ae_withDensity_iff (density_meas 0 1).ennreal_ofReal).mpr ?_
  have k : ∀ᵐ y ∂μ.prod (volume : Measure ℝ), 0 ≤ y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (MassLaplace.supported.mp p.support)
  filter_upwards [k] with y q
  refine fun e => ⟨q,Classical.byContradiction fun n => e ?_⟩
  rw [density,ite_eq_right n,ENNReal.ofReal_zero]

theorem Conservation.domination (h : Conservation D B) (p : MassUV.Law F μ)
    (r : D.pairs = shells μ) : shells μ ≪ B.pairs := by
  intro V v
  have j := h.null v
  rw [r] at j
  refine measure_mono_null_ae ?_ j
  filter_upwards [shell_strict p] with y q using fun w => ⟨q,w⟩

theorem shell_weight {x E : ℝ} (q : 0 ≤ x) (u : x < E) :
    0 < density 0 1 (x,E) := by
  simp only [density,ite_eq_left u,coefficient,Nat.mul_zero,pow_zero,one_mul,MassProfile.shell]
  exact mul_pos (sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ u q (by decide : 2 ≠ 0))))
    (exp_pos _)

theorem shell_window (p : MassUV.Law F μ) (u : a < b)
    (n : shells μ (S ×ˢ Ioo a b) = 0) : μ (S ∩ Iio b) = 0 := by
  rw [shells,withDensity_apply_eq_zero (density_meas _ _).ennreal_ofReal] at n
  refine measure_mono_null_ae (t:=∅) ?_ (measure_empty (μ:=μ))
  filter_upwards [Measure.measure_ae_null_of_prod_null n,MassLaplace.supported.mp p.support]
    with x e q
  rintro ⟨j,r⟩
  have v := max_lt u (show x < b from r)
  have w : 0 < volume (Ioo (max a x) b) := isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr v)
  exact False.elim (w.ne' (measure_mono_null (by
    rintro E ⟨m,t⟩
    obtain ⟨f,g⟩ := max_lt_iff.mp m
    exact ⟨(ENNReal.ofReal_pos.mpr (shell_weight q g)).ne',j,f,t⟩) e))

theorem Conservation.window (h : Conservation D B) (p : MassUV.Law F μ)
    (r : D.pairs = shells μ) (u : a < b)
    (n : B.pairs (S ×ˢ Ioo a b) = 0) : μ (S ∩ Iio b) = 0 :=
  shell_window p u (h.domination p r n)

theorem Conservation.threshold (h : Conservation D B) (p : MassUV.Law F μ)
    (r : D.pairs = shells μ) (n : B.pairs (Prod.snd ⁻¹' Ioo 0 b) = 0) :
    μ (Iio b) = 0 := by
  rcases le_or_gt b 0 with e|e
  · exact measure_mono_null (fun _ w => lt_of_lt_of_le w e) p.support
  have v := h.window (S:=univ) p r e (measure_mono_null (fun _ w => w.2) n)
  rwa [univ_inter] at v

end
end Theory.JointShell
