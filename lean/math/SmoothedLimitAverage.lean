import math.SmoothedLimitMultiplier

/-!
# A finite time integral suppresses arbitrarily large energies
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Filter Topology Complex intervalIntegral

def wave (w t : ℝ) := exp (-I * w * t)

def integrated (a b w : ℝ) := ∫ t in a..b, wave w t

theorem wave_norm (w t : ℝ) : ‖wave w t‖ = 1 := by simp [wave,norm_exp]

theorem integrated_cont (a b : ℝ) : Continuous (integrated a b) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := wave)
    (by unfold wave Function.uncurry; fun_prop) a b

theorem integrated_decay (a b w : ℝ) : ‖integrated a b w‖ * |w| ≤ 2 := by
  have d (s : ℝ) : HasDerivAt (wave w) (wave w s * (-I * w)) s := by
    simpa only [ofReal_one,mul_one] using! ((hasDerivAt_id' s).ofReal_comp.const_mul (-I * (w:ℂ))).cexp
  have c : Continuous (fun t => wave w t * (-I * w)) := by unfold wave; fun_prop
  have k := integral_eq_sub_of_hasDerivAt (fun s _ => d s) (c.intervalIntegrable a b)
  rw [integral_mul_const] at k
  have z := (congrArg norm k).le.trans (norm_sub_le _ _)
  simpa only [norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_eq_abs,wave_norm,
    integrated,one_add_one_eq_two] using z

def averageAt (a b z : ℝ) := if z = 0 then (0:ℂ) else integrated a b (Real.log z)

theorem average_cont (a b : ℝ) : Continuous (averageAt a b) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto _ _ (𝓝 (averageAt a b 0))
    rw [show averageAt a b 0 = 0 by simp [averageAt],NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    have j := Real.tendsto_log_nhdsNE_zero.eventually
      (eventually_lt_atBot (-(2/ε)))
    filter_upwards [eventually_nhdsWithin_iff.mp j] with x hx
    by_cases e : x = 0
    · simpa [averageAt,e] using hε
    have h : 2/ε < |Real.log x| :=
      (show 2/ε < -Real.log x by linarith [show Real.log x < -(2/ε) from hx e]).trans_le (neg_le_abs _)
    have p : 0 < |Real.log x| := lt_trans (by positivity : 0 < 2/ε) h
    rw [averageAt,ite_eq_right e]
    apply lt_of_mul_lt_mul_right _ p.le
    exact (integrated_decay a b _).trans_lt ((div_lt_iff₀ hε).mp h |>.trans_eq (mul_comm _ _))
  · apply ((integrated_cont a b).continuousAt.comp (Real.continuousAt_log hz)).congr
    filter_upwards [eventually_ne_nhds hz] with x hx
    exact (ite_eq_right hx).symm

def average (a b : ℝ) : ComplexBand :=
  ⟨fun z => averageAt a b z.val,(average_cont a b).comp continuous_subtypeVal⟩

theorem average_zero (a b : ℝ) : average a b 0 = 0 := by simp [average,averageAt]

theorem phase_eq (z : Band) (t : ℝ) :
    bandPhase (-t) z = z.val * wave (Real.log z.val) t := by
  change (z.val:ℂ) * exp ((-I * (((↑(Real.negMulLog z.val) : ℂ) / ↑z.val).re : ℂ)) * ↑(-t)) = _
  by_cases e : z.val = 0
  · rw [e,ofReal_zero,zero_mul,zero_mul]
  rw [← ofReal_div,ofReal_re,Real.negMulLog_eq_neg]
  dsimp only
  rw [neg_div,mul_div_cancel_left₀ _ e,ofReal_neg,ofReal_neg,wave]
  congr 2
  ring

theorem average_eq (a b : ℝ) :
    average a b * lift coord = ∫ t in a..b, bandPhase (-t) := by
  ext z : 1
  let L := ContinuousMap.evalCLM ℂ (M := ℂ) z
  have c : Continuous fun t => bandPhase (-t) := bandPhase_cont.comp continuous_neg
  change averageAt a b z.val * (z.val:ℂ) = L (∫ t in a..b, bandPhase (-t))
  rw [← L.intervalIntegral_comp_comm (c.intervalIntegrable _ _)]
  change _ = ∫ t in a..b, bandPhase (-t) z
  simp_rw [phase_eq]
  rw [integral_const_mul,mul_comm,averageAt]
  split
  · simp_all only [ofReal_zero,zero_mul]
  · rfl

end
end Theory.EuclideanWord
