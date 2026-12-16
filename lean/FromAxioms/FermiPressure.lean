import FromAxioms.FermiSphere

/-!
# Relativistic pressure crossover

Differentiate the mass-shell energy for the speed. Scaling the same
integral by the two limiting momentum scales gives the nonrelativistic
and ultrarelativistic coefficients without discarding the low modes.
-/
namespace FromAxioms.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

def dispersion (m c q : ℝ) := c * √((m*c)^2 + q^2)
def speed (m c q : ℝ) := c * q / √((m*c)^2 + q^2)

theorem velocity {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (q : ℝ) :
    HasDerivAt (dispersion m c) (speed m c q) q := by
  have hs : (m*c)^2 + q^2 ≠ 0 := by positivity
  have h := (((hasDerivAt_id' q).pow 2).const_add ((m*c)^2)).sqrt hs
  convert h.const_mul c using 1 <;> try rfl
  norm_num [speed]
  ring

def profile (a b : ℝ) := ∫ x in (0:ℝ)..1, x^4 / √(a^2 + (b*x)^2)

theorem scaled {p m c : ℝ} (n : ℝ) {r : ℝ} (hr : 0 < r) :
    pressure n p (speed m c) =
      n * (c * p^2 / r) * profile (m*c/r) (p/r) := by
  have he (x : ℝ) : 3 * x^2 * (p*x*speed m c (p*x)/3) =
      (c*p^2/r) * (x^4 / √((m*c/r)^2 + (p/r*x)^2)) := by
    rw [speed,show (m*c/r)^2 + (p/r*x)^2 = ((m*c)^2+(p*x)^2)/r^2 by ring,
      Real.sqrt_div (by positivity),Real.sqrt_sq hr.le]
    field_simp
  unfold pressure profile
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,mul_assoc]

theorem light_limit : Tendsto (fun a => profile a 1) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  have hi : (∫ x in (0:ℝ)..1, x^3) = 1/4 := by rw [integral_pow]; norm_num
  rw [← hi]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun a x => x^4 / √(a^2 + (1*x)^2)) (fun x => x^3) ?_ ?_
    ((continuous_id.pow 3).intervalIntegrable _ _) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    exact (show Continuous (fun x : ℝ => x^4 / √(a^2 + (1*x)^2)) by
      fun_prop (disch := intro x; positivity)).aestronglyMeasurable
  · filter_upwards with a
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hp := hx.1
    have hs : x ≤ √(a^2 + (1*x)^2) := (Real.le_sqrt hp.le (by positivity)).mpr
      (by nlinarith [sq_nonneg a])
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (hp.trans_le hs)]
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ x^3 by positivity)]
  · filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hp := hx.1
    have hh : ContinuousAt (fun a : ℝ => x^4 / √(a^2 + (1*x)^2)) 0 := by
      fun_prop (disch := positivity)
    have he : x^4 / √((0:ℝ)^2 + (1*x)^2) = x^3 := by
      rw [one_mul,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq hp.le]
      field_simp
    exact he ▸ hh.continuousWithinAt (s := Ioi 0)


theorem slow_limit : Tendsto (profile 1) (𝓝 (0:ℝ)) (𝓝 (1/5)) := by
  have hc : Continuous (profile 1) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun b x => x^4 / √(1^2 + (b*x)^2)) ?_ _ _
    unfold Function.uncurry
    fun_prop (disch := intro x; positivity)
  have he : profile 1 0 = 1/5 := by
    simp [profile,integral_pow]
    norm_num
  rw [← he]
  exact hc.continuousAt

theorem count_pos {ℏ p : ℝ} (hh : 0 < ℏ) (hp : 0 < p) : 0 < count ℏ p := by
  rw [count_eq ℏ hp.le]
  positivity

/-- At fixed mass and speed of light, take the density from the Fermi sphere. -/
theorem ultrarelativistic {ℏ m c : ℝ} (hh : 0 < ℏ) (hm : 0 < m) (hc : 0 < c) :
    Tendsto (fun p => pressure (count ℏ p) p (speed m c) / (count ℏ p * p * c))
      atTop (𝓝 (1/4)) := by
  have ht : Tendsto (fun p : ℝ => m*c/p) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    exact div_pos (mul_pos hm hc) hp
  refine (light_limit.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  have hn := count_pos hh hp
  rw [Function.comp_apply,scaled _ hp,div_self hp.ne']
  field_simp

theorem nonrelativistic {ℏ m c : ℝ} (hh : 0 < ℏ) (hm : 0 < m) (hc : 0 < c) :
    Tendsto (fun p => pressure (count ℏ p) p (speed m c) / (count ℏ p * energy m p))
      (𝓝[>] 0) (𝓝 (2/5)) := by
  have ht : Tendsto (fun p : ℝ => p/(m*c)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using hi.div_const (m*c)
  have hr := (slow_limit.comp ht).const_mul 2
  rw [show (2:ℝ)*(1/5)=2/5 by ring] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  have hn := count_pos hh hp'
  rw [Function.comp_apply,scaled _ (mul_pos hm hc),div_self (mul_pos hm hc).ne',energy]
  field_simp


end
end FromAxioms.FermiGas
