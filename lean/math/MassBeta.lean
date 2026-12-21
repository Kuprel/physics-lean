import Mathlib

/-!
# The two compact integrals needed to invert the scalar shell

Only their ratio is needed. A polynomial primitive times a power
of the semicircle density gives the exact rational value.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Real

def arc (z : ℝ) := √(z*(1-z))
def area := ∫ z in Ioi (0:ℝ), arc z
def primitive (z : ℝ) := (-(1/5:ℝ)*z^2 - 7/40*z - 7/48) * arc z ^ 3

theorem arc_cont : Continuous arc := by unfold arc; fun_prop

theorem localize (f : ℝ → ℝ) :
    (∫ z in Ioi (0:ℝ), f z * arc z) = ∫ z in (0:ℝ)..1, f z * arc z := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h (z : ℝ) (p : z ∉ Ioc (0:ℝ) 1) : f z * arc z = 0 := by
    rw [arc,Real.sqrt_eq_zero_of_nonpos,mul_zero]
    by_cases u : 0 < z
    · exact mul_nonpos_of_nonneg_of_nonpos u.le (sub_nonpos.mpr
        (le_of_not_ge fun v => p ⟨u,v⟩))
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt u) (by linarith)
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z p => h z (fun v => p v.1))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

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

theorem primitive_deriv {z : ℝ} (p : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt primitive ((z^3-7/32) * arc z) z := by
  have a : 0 < z*(1-z) := mul_pos p.1 (sub_pos.mpr p.2)
  have g : HasDerivAt arc ((1-2*z)/(2*arc z)) z := by
    have e := ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)).sqrt a.ne'
    exact e.congr_deriv (by simp only [Pi.mul_apply,arc]; ring)
  have v := ((((hasDerivAt_id' z).pow 2).const_mul (-(1/5:ℝ))).sub
    ((hasDerivAt_id' z).const_mul (7/40))).sub_const (7/48)
  apply (v.mul (g.pow 3)).congr_deriv
  have k : arc z ^ 2 = z*(1-z) := Real.sq_sqrt a.le
  have q : 0 < arc z := Real.sqrt_pos.mpr a
  norm_num
  field_simp
  ring_nf
  simp only [k]
  ring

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
