import math.BMNDiagramLine

/-!
# Cancellation of the one-loop pole in bubble ratios
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real

def ratio (a b e : ℝ) := line a b e / line 1 1 e

theorem line_one : ∀ᶠ e in 𝓝[>] (0:ℝ), line 1 1 e =
    exp (logBlock 0 0 e)/(e*(1-2*e)) := by
  simpa using line_eval 0 0 (by norm_num)

theorem pole : Tendsto (fun e => e*line 1 1 e) (𝓝[>] 0) (𝓝 1) := by
  have c (u : ℝ) : Tendsto (logFactor u) (𝓝[>] 0) (𝓝 0) := (logFactor_cubic u).value
  have b := (((((c (1+0+0)).add (c (-1-0))).add (c (-1-0))).sub (c 0)).sub
    (c 0)).sub (c (-2-0-0))
  have d := b.rexp.div ((regulator.const_mul 2).const_sub 1) (by norm_num)
  norm_num only [zero_add,sub_zero,exp_zero,mul_zero,div_one] at d
  apply d.congr'
  filter_upwards [line_one,self_mem_nhdsWithin] with e u he
  have p : 0 < e := he
  rw [u,← div_div,← mul_div_assoc,mul_div_cancel₀ _ p.ne']
  simp only [Pi.div_apply,logBlock,add_zero,sub_zero]

theorem ratio_normalized (x y : ℝ) (h : 0 < 1+x+y) :
    (fun e => ratio (1+x*e) (1+y*e) e) =ᶠ[𝓝[>] 0] normalized x y := by
  filter_upwards [line_eval x y h,line_one,self_mem_nhdsWithin] with e p q he
  have u : 0 < e := he
  rw [ratio,p,q,normalized,exp_sub]
  have r (a b c d f : ℝ) : a/(c*e*d)/(b/(e*f)) = f*(a/b)/(c*d) := by
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div,show a*(e*f)=e*(f*a) by ring,
      show c*e*d*b=e*(b*(c*d)) by ring,mul_div_mul_left _ _ u.ne',mul_div_assoc',div_div]
  exact r _ _ _ _ _

end
end Theory.PlaneWave.Diagram
