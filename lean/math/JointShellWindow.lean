import math.JointShellEnergy
import math.JointShellCompact

/-!
# Mass distribution on a bounded set of energies

The energy measure weighted by mass to power 2n evaluates the 2nth
mass moment of every bounded energy window. This gives a determinate
compact moment problem without taking derivatives at time zero.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {Q R : Measure (ℝ × ℝ)} {n : ℕ} {A B : Set ℝ} {t L : ℝ}

def window (Q : Measure (ℝ × ℝ)) (A : Set ℝ) :=
  (Q.restrict (Prod.snd ⁻¹' A)).map Prod.fst

theorem window_apply (Q : Measure (ℝ × ℝ)) (A : Set ℝ) (u : MeasurableSet B) :
    window Q A B = Q (B ×ˢ A) := by
  rw [window,Measure.map_apply measurable_fst u,Measure.restrict_apply (measurable_fst u)]
  rfl

theorem Supported.window_mem (h : Supported Q) (a : MeasurableSet A) (b : A ⊆ Iic L) :
    ∀ᵐ x ∂window Q A, x ∈ Icc 0 L := by
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mpr
  filter_upwards [ae_restrict_of_ae h.cone,ae_restrict_mem (measurable_snd a)] with y e k
  exact ⟨e.1,e.2.trans (b k)⟩

theorem Supported.window_power (h : Supported Q) (a : MeasurableSet A) (b : A ⊆ Iic L)
    (n : ℕ) : (∫ m, m^(2*n) ∂window Q A) = (energies Q n).real A := by
  let := h.finite
  have j : Integrable (coefficient n) (Q.restrict (Prod.snd ⁻¹' A)) := by
    refine (integrable_const (L^(2*n))).mono' (coefficient_meas n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae h.cone,ae_restrict_mem (measurable_snd a)] with y e k
    rw [Real.norm_of_nonneg (coefficient_pos _ _)]
    exact pow_le_pow_left₀ e.1 (e.2.trans (b k)) _
  rw [window,integral_map measurable_fst.aemeasurable (by fun_prop),Measure.real,energies,
    Measure.map_apply measurable_snd a,withDensity_apply _ (measurable_snd a),
    ← ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ (coefficient_pos n)),
    ENNReal.toReal_ofReal (integral_nonneg (coefficient_pos n))]
  rfl

theorem window_eq (h : Supported Q) (g : Supported R) (e : ∀ n, energies Q n = energies R n)
    (a : MeasurableSet A) (b : A ⊆ Iic L) (p : 0 < L) : window Q A = window R A := by
  let := h.finite
  let := g.finite
  have : IsFiniteMeasure (window Q A) := by unfold window; infer_instance
  have : IsFiniteMeasure (window R A) := by unfold window; infer_instance
  apply compact_unique p (h.window_mem a b) (g.window_mem a b)
  intro n
  rw [h.window_power a b,g.window_power a b,e]

end
end Theory.JointShell
