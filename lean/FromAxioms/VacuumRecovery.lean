import FromAxioms.RelativeEntropyTail

/-!
# Convergence of the entropy for bounded preparations

Uniform control of preparations is only needed at the earliest cut.
For later cuts positivity and monotonicity already supply an
integrable majorant. Continuity in the spectral parameter follows
by moving the two graph cores with the square root of that parameter.
-/

namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Submodule Set Filter Topology CutEntropy MeasureTheory Real
open scoped InnerProductSpace ClosedSubmodule

def spectralMeasure : Measure Param := (volume : Measure ℝ).comap (Subtype.val : Param → ℝ)

theorem integral_bound (C : ℝ) : Integrable (fun r : Param => C*(1+(r:ℝ)^2)⁻¹) spectralMeasure :=
  ((integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
    integrable_inv_one_add_sq.integrableOn).const_mul C

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : ℝ → Algebra H} (inc : Monotone M) (a : H) (ha : ‖a‖ = 1)
    (cyc : ∀ t, Cyclic (M t) a) {ψ : X → H} (p : Continuous ψ) (u : ∀ x, ‖ψ x‖ = 1)

theorem spectral_continuity (x : X) (t : ℝ) :
    Continuous ((system M inc a ha cyc p u).deficit x t) := by
  let b := fun r : Param => √(r:ℝ) • a
  have cb : Continuous b := continuous_subtype_val.sqrt.smul continuous_const
  let K := fun r : Param => generated (direct (M t) (b r)) (ψ x)
  have dir : Core K := by
    apply generated_core (f:=fun T : M t => fun r => direct (M t) (b r) T (ψ x))
    intro T
    exact vec_cont (T.val.continuous.comp cb) continuous_const
  have opp : Core (fun r => (K r)ᗮ) := by
    unfold K b
    simp_rw [cores ((cyc t).scaled _)]
    apply generated_core (f:=fun Y : opposite (M t) => fun r => dual (M t) (b r) Y (ψ x))
    intro Y
    exact vec_cont continuous_const (((star Y.val).continuous.comp cb).neg)
  let : ∀ r, (K r).HasOrthogonalProjection := fun r => projected _ _
  have ev := dir.projection opp (vec (ψ x) 0)
  have hr : Continuous (fun r : Param => (r:ℝ)) := continuous_subtype_val
  exact (continuous_const.div (continuous_const.add hr)
    (fun r => (add_pos zero_lt_one r.property).ne')).sub
      ((ev.norm.pow 2).div hr (fun r => r.property.ne'))

theorem recover {y : ℕ → X} {x : X} (lim : Tendsto y atTop (𝓝 x))
    {t C : ℝ} (hc : 1 ≤ C) (B : ℕ → M t)
    (rep : ∀ n, ψ (y n) = (B n).val a) (norm : ∀ n, ‖(B n).val‖^2 ≤ C) :
    Tendsto (fun n => (system M inc a ha cyc p u).entropy spectralMeasure (y n) t)
      atTop (𝓝 ((system M inc a ha cyc p u).entropy spectralMeasure x t)) := by
  let G := system M inc a ha cyc p u
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun n => G.deficit (y n) t) (f:=G.deficit x t) _
    (.of_forall fun n => (spectral_continuity inc a ha cyc p u (y n) t).aestronglyMeasurable)
    ?_ (integral_bound C) (ae_of_all _ fun r => (G.continuous t r).continuousAt.tendsto.comp lim)
  filter_upwards with n
  refine ae_of_all _ fun r => ?_
  rw [Real.norm_of_nonneg (G.nonneg (y n) t r),← div_eq_mul_inv]
  refine (deficit_le inc a ha cyc p u hc (B n) (rep n) (norm n) r).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (by positivity)
    (by nlinarith only [show 0 < (r:ℝ) from r.property])

end
end FromAxioms.RelativeGraph
