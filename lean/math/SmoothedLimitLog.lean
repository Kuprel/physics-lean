import math.SmoothedLimitBand

/-!
# The energy operator on the range of a transfer step
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open HeatGenerator Set

def weight : FunctionOnBand :=
  ⟨fun z => Real.negMulLog z.val,Real.continuous_negMulLog.comp continuous_subtype_val⟩

/-- Differentiation is in the uniform norm, including spectral value zero. -/
theorem power_derivative :
    HasDerivWithinAt (fun t => power t * coord * coord) (-(coord * weight)) halfLine 0 := by
  let f := fun t => -(power t * coord * weight)
  have hc : Continuous f := (weighted.mul continuous_const).neg
  have e (t : ℝ) (ht : 0 ≤ t) : power t * coord * coord =
      (∫ s in (0:ℝ)..t, f s) + power 0 * coord * coord := by
    rw [← sub_eq_iff_eq_add]
    ext z
    let L := ContinuousMap.evalCLM ℝ (M := ℝ) z
    change _ = L (∫ s in (0:ℝ)..t, f s)
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    rcases z.property.1.eq_or_lt with h|h
    · simp [f,L,coord,← h]
    let g := fun t : ℝ => z.val ^ t * z.val * z.val
    have d (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt g (L (f s)) s := by
      rw [uIcc_of_le ht] at hs
      apply (((hasDerivAt_id' s).const_rpow h).mul_const z.val |>.mul_const z.val).congr_deriv
      change _ = -(z.val ^ max s 0 * z.val * (-(z.val) * Real.log z.val))
      rw [max_eq_left hs.1]
      ring
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((L.continuous.comp hc).intervalIntegrable _ _)
    simp only [g] at i
    change z.val ^ max t 0 * z.val * z.val - z.val ^ max (0:ℝ) 0 * z.val * z.val = _
    rw [max_eq_left ht,max_self]
    exact i.symm
  have d := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have a := (d.add_const (power 0 * coord * coord)).hasDerivWithinAt (s := halfLine)
  have b : f 0 = -(coord * weight) := by simp [f,power_zero]
  rw [b] at a
  exact a.congr (fun t ht => e t ht) (e 0 le_rfl)

namespace Sample
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {M : Sample X E} (m : M.Cyclic)

theorem heat_core (x : E) :
    (M.T (M.T x), M.calculus weight (M.T x)) ∈ (energy m).graph := by
  let L : FunctionOnBand →L[ℝ] (E →L[ℂ] E) :=
    ⟨M.calculus.toAlgHom.toLinearMap,M.continuous⟩
  let V := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).comp L
  have d := V.hasFDerivAt.comp_hasDerivWithinAt 0 power_derivative
  change HasDerivWithinAt (fun t => M.calculus (power t * coord * coord) x)
    (M.calculus (-(coord * weight)) x) halfLine 0 at d
  simp only [map_neg,mul_comm coord weight,map_mul,M.identity,neg_apply,mul_apply_eq_comp] at d
  change HasDerivWithinAt (fun t => (heat m).T t (M.T (M.T x)))
    (-(M.calculus weight (M.T x))) halfLine 0 at d
  refine (energy m).mem_graph_iff.mpr ⟨⟨_,d.differentiableWithinAt⟩,rfl,?_⟩
  exact (congrArg Neg.neg (d.derivWithin HeatGenerator.unique)).trans (neg_neg _)

theorem log_graph (x : E) : (M.T x,M.calculus weight x) ∈ (energy m).graph := by
  refine (dense m).induction_on x
    ((self_adjoint m).isClosed.preimage
      (M.T.continuous.prodMk (M.calculus weight).continuous)) ?_
  exact heat_core m

end Sample

end
end Theory.EuclideanWord
