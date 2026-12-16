import FromAxioms.QEDScattering

/-!
# Four-dimensional Pauli–Villars radial integrals

After shifting the loop momentum use t = |ℓ|². In the convention
d⁴ℓ/(2π)⁴ the radial measure is t dt/(16π²). Keep the common upper
endpoint until all regulator species have been combined. The two
primitives below separate a logarithm from a potential photon mass.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology

def density (D t : ℝ) := t / (t+D)^2
def surface (D t : ℝ) := (t/2+D) * density D t

def L (D T : ℝ) := ∫ t in (0:ℝ)..T, density D t
def H (D T : ℝ) := ∫ t in (0:ℝ)..T, surface D t

variable {D T : ℝ}

theorem density_cont (h : 0 < D) (hT : 0 ≤ T) :
    ContinuousOn (density D) (uIcc 0 T) := by
  rw [uIcc_of_le hT]
  exact continuousOn_id.div (by fun_prop) fun t ht =>
    pow_ne_zero _ (ne_of_gt (add_pos_of_nonneg_of_pos ht.1 h))

theorem eval_L (h : 0 < D) (hT : 0 ≤ T) :
    L D T = log (T+D) - log D + D/(T+D) - 1 := by
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun x => log (x+D) + D/(x+D)) (density D t) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have ht' := (add_pos_of_nonneg_of_pos ht.1 h).ne'
    have ha := (hasDerivAt_id' t).add_const D
    convert (ha.log ht').add ((hasDerivAt_const t D).div ha ht') using 1
    all_goals try rfl
    unfold density
    field_simp
    ring
  rw [L,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (density_cont h hT).intervalIntegrable,zero_add,div_self h.ne']
  ring

theorem eval_H (h : 0 < D) (hT : 0 ≤ T) :
    H D T = (T-D+D^2/(T+D))/2 := by
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun x => (x-D+D^2/(x+D))/2) (surface D t) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have ht' := (add_pos_of_nonneg_of_pos ht.1 h).ne'
    convert (((hasDerivAt_id' t).sub_const D).add
      ((hasDerivAt_const t (D^2)).div ((hasDerivAt_id' t).add_const D) ht')).div_const 2 using 1
    all_goals try rfl
    unfold surface density
    field_simp
    ring
  have hc : ContinuousOn (surface D) (uIcc 0 T) :=
    ContinuousOn.mul (by fun_prop) (density_cont h hT)
  rw [H,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,zero_add]
  field_simp
  ring


theorem drift {d : ℝ} (hd : 0 < d) : Tendsto (fun T => T+d) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hd.le) tendsto_id

theorem log_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun T => log (T+a) - log (T+b)) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.add ((drift hb).const_div_atTop (a-b))
  rw [add_zero] at h
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  rw [log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  change log (1+(a-b)/(T+b)) = _
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun T => L a T - L b T) atTop (𝓝 (log b - log a)) := by
  have h := ((log_shift ha hb).add (tendsto_const_nhds (x := log b - log a))).add
    (((drift ha).const_div_atTop a).sub ((drift hb).const_div_atTop b))
  rw [sub_zero,add_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [eval_L ha hT,eval_L hb hT]
  ring

def twice (f : ℝ → ℝ) (D R : ℝ) := f D - 2*f (D+R) + f (D+2*R)
def pvLog (D R : ℝ) := 2*log (D+R) - log (D+2*R) - log D

theorem logarithm (h : 0 < D) {R : ℝ} (hr : 0 < R) :
    Tendsto (fun T => twice (fun d => L d T) D R) atTop (𝓝 (pvLog D R)) := by
  have h₁ : 0 < D+R := by positivity
  have h₂ : 0 < D+2*R := by positivity
  have he := (difference h h₁).sub (difference h₁ h₂)
  unfold pvLog
  convert he using 2
  · unfold twice; ring
  · ring

theorem no_surface (h : 0 < D) {R : ℝ} (hr : 0 < R) :
    Tendsto (fun T => twice (fun d => H d T) D R) atTop (𝓝 0) := by
  have h₁ : 0 < D+R := by positivity
  have h₂ : 0 < D+2*R := by positivity
  have he := ((((drift h).const_div_atTop (D^2)).sub
    (((drift h₁).const_div_atTop ((D+R)^2)).const_mul 2)).add
    ((drift h₂).const_div_atTop ((D+2*R)^2))).div_const 2
  simp only [mul_zero,sub_zero,add_zero,zero_div] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [twice,eval_H h hT,eval_H h₁ hT,eval_H h₂ hT]
  ring


end
end FromAxioms.QEDLoop
