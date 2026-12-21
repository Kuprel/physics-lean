import math.PointAction

/-!
# Continuity of bounded spectral averages in the state
-/
namespace Theory.PointSpectrum
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory WilsonSpectrum
open scoped InnerProductSpace Classical

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : Resolution X H} {s t : Set X} {μ : Measure X}

theorem Valid.average (d : Valid P) {f : X → ℝ} (b : Measurable f)
    (r : ∀ x, |f x| ≤ 1) :
    Continuous (fun v => ∫ x, f x ∂P.diag v) := by
  let w : Weight X := ⟨fun x => Real.sqrt ((1+f x)/2), by fun_prop, fun x => by
    obtain ⟨_,a⟩ := abs_le.mp (r x)
    exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by linarith)⟩⟩
  have e (v : H) : (∫ x, f x ∂P.diag v) = 2*‖d.apply w v‖^2 - ‖v‖^2 := by
    let := d.finite v
    have j : Integrable f (P.diag v) :=
      (integrable_const (1:ℝ)).mono' b.aestronglyMeasurable (ae_of_all _ fun x =>
        by rw [Real.norm_eq_abs]; exact r x)
    have a (x : X) : (w.val x)^2 = (1+f x)/2 :=
      Real.sq_sqrt (by linarith [(abs_le.mp (r x)).1])
    rw [d.integral,← d.total]
    simp_rw [a]
    rw [integral_div,integral_add (integrable_const _) j,integral_const,smul_eq_mul]
    ring
  simp_rw [e]
  exact (continuous_const.mul ((d.continuous w).norm.pow 2)).sub (continuous_id.norm.pow 2)

theorem project (b : MeasurableSet s) (v : H) :
    ‖P.proj s v‖^2 = (P.diag v).real s := by
  have h := (P.proj s).adjoint_inner_left (P.proj s v) v
  have a : P.proj s (P.proj s v) = P.proj s v := by
    rw [← ContinuousLinearMap.comp_apply,P.mul b b,inter_self]
  rw [P.adj b,a,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,P.eval b]
  exact h

theorem zero_projection (b : MeasurableSet s) (d : Valid P) (v : H) :
    P.proj s v = 0 ↔ P.diag v s = 0 := by
  let := d.finite v
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),← project b]
  simp

end
end Theory.PointSpectrum
