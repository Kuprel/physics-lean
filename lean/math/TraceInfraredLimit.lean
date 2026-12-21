import math.TraceInfraredTail

/-!
# A monotone positive correlation decays faster than its last finite moment
-/
namespace Theory.TraceInfrared
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real LaplaceTests

variable {μ : Measure ℝ} {F L : ℝ → ℝ} {a b m s t : ℝ}

variable {n : ℕ}

theorem lower (p : Positive F) (q : 0 < t)
    (i : IntegrableOn (fun x => x^n*F x) (Ioi (t/2))) :
    t^(n+1)*F t ≤ 2^(n+1) * ∫ x in Ioi (t/2), x^n * F x := by
  have a := half_pos q
  have b : t/2 < t := half_lt_self q
  have g : ∀ᵐ x ∂volume.restrict (Ioi (t/2)), 0 ≤ x^n * F x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x v
    have u := a.trans (mem_Ioi.mp v)
    exact mul_nonneg (by positivity) (p.nonneg _ u)
  have k : t^(n+1)*F t =
      2^(n+1) * ∫ _x in Ioc (t/2) t, (t/2)^n * F t := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr b.le),
      pow_succ,pow_succ,div_pow]
    field_simp
    ring
  rw [k]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (setIntegral_mono_set (s:=Ioc (t/2) t) i g
    (Eventually.of_forall Ioc_subset_Ioi_self))) (by positivity)
  refine integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
    (i.mono_set Ioc_subset_Ioi_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x e
  exact mul_le_mul (pow_le_pow_left₀ a.le e.1.le n)
    (p.antitone (a.trans e.1) q e.2) (p.nonneg _ q) (pow_nonneg (a.trans e.1).le _)

theorem decay (p : Positive F) (i : IntegrableOn (fun x => x^n*F x) (Ioi 1)) :
    Tendsto (fun x => x^(n+1)*F x) atTop (𝓝 0) := by
  have k : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h := (tendsto_integral_Ioi_zero (f:=fun x => x^n*F x) (μ:=volume) k).const_mul
    ((2:ℝ)^(n+1))
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t q
    exact mul_nonneg (by positivity) (p.nonneg _ q)
  filter_upwards [eventually_gt_atTop (0:ℝ),k.eventually (eventually_ge_atTop 1)] with t q e
  exact lower p q (i.mono_set (Ioi_subset_Ioi e))

theorem line_decay (r : Represents L μ) (z : μ {0} = 0)
    (h : IntegrableOn (fun m => (m^4)⁻¹) (Ioc 0 1) μ) :
    Tendsto (fun t => t^4*L t) atTop (𝓝 0) := by
  have w := cubic r z h zero_lt_one zero_lt_one
  simp only [one_mul] at w
  exact decay r.positive w

theorem local_decay (r : Represents L μ) (z : μ {0} = 0)
    (h : IntegrableOn (fun m => (m^4)⁻¹) (Ioc 0 1) μ) (d : MassUV.Law F μ) :
    Tendsto (fun t => t^6 * F t) atTop (𝓝 0) := by
  have e := RadialTrace.mixture_positive r.support d.integrable
  exact decay (e.congr (fun _ p => (d.value _ p).symm)) (fifth r z h d zero_lt_one)

end
end Theory.TraceInfrared
