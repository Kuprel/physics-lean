import math.MassBeta

/-!
# The two compact integrals needed to invert the scalar shell

Only their ratio is needed. A polynomial primitive times a power
of the semicircle density gives the exact rational value.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Real

def area := ∫ z in Ioi (0:ℝ), arc z

theorem area_pos : 0 < area := by
  have e : area = ∫ z in Ioc (0:ℝ) 1, arc z := by
    simpa [area,intervalIntegral.integral_of_le zero_le_one] using localize (fun _ => 1)
  rw [e]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg (z*(1-z))))
      (arc_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr
  have b : Ioo (0:ℝ) 1 ⊆ Function.support arc ∩ Ioc 0 1 := by
    intro z p
    exact ⟨(Real.sqrt_pos.mpr (mul_pos p.1 (sub_pos.mpr p.2))).ne',p.1,p.2.le⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono b)

theorem third :
    (∫ z in Ioi (0:ℝ), z^3 * arc z) = 7/32 * area := by
  have c : Continuous (fun z => (z^3-7/32) * arc z) :=
    (by have := arc_cont; fun_prop)
  have p : Continuous primitive := by unfold primitive arc; fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    p.continuousOn (fun _ h => primitive_deriv h) (c.intervalIntegrable 0 1)
  have h : (∫ z in (0:ℝ)..1, (z^3-7/32) * arc z) = 0 := by
    simpa [primitive,arc] using eq
  have j := localize fun _ => 1
  simp only [one_mul] at j
  have v : Continuous (fun z => z^3 * arc z) := (continuous_id.pow 3).mul arc_cont
  rw [area,j,localize (fun z => z^3),← intervalIntegral.integral_const_mul]
  have q : Continuous (fun z => 7/32 * arc z) := continuous_const.mul arc_cont
  rw [← sub_eq_zero,← intervalIntegral.integral_sub (v.intervalIntegrable _ _)
    (q.intervalIntegrable _ _)]
  simp_rw [← sub_mul]
  exact h

end
end Theory.MassUV
