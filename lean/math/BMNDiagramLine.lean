import math.BMNDiagramBubble

/-!
# Gamma form of a massless propagator integral at unit momentum
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real

/-- The common factor (4π)^(-d/2) is suppressed, with d = 4-2e. -/
def line (a b e : ℝ) :=
  Gamma (a+b-(2-e))*Gamma (2-e-a)*Gamma (2-e-b) /
    (Gamma a*Gamma b*Gamma (4-2*e-a-b))

theorem line_swap (a b e : ℝ) : line a b e = line b a e := by
  unfold line
  rw [add_comm b a,sub_right_comm _ b a,mul_right_comm _ (Gamma (2-e-a)),mul_comm (Gamma b)]

theorem positive_factor (r : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < 1+r*e := by
  have s := (regulator.const_mul r).const_add 1
  exact s.eventually (lt_mem_nhds (by simp))

theorem block_value (x y : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), exp (logBlock x y e) =
      Gamma (1+(1+x+y)*e)*Gamma (1+(-1-x)*e)*Gamma (1+(-1-y)*e) /
        (Gamma (1+x*e)*Gamma (1+y*e)*Gamma (1+(-2-x-y)*e)) := by
  filter_upwards [positive_factor (1+x+y),positive_factor (-1-x),positive_factor (-1-y),
    positive_factor x,positive_factor y,positive_factor (-2-x-y)] with e hp hi hj hx hy hz
  simp only [logBlock,logFactor,exp_sub,exp_add,exp_log (Gamma_pos_of_pos hp),
    exp_log (Gamma_pos_of_pos hi),exp_log (Gamma_pos_of_pos hj),exp_log (Gamma_pos_of_pos hx),
    exp_log (Gamma_pos_of_pos hy),exp_log (Gamma_pos_of_pos hz)]
  ring

theorem line_eval (x y : ℝ) (h : 0 < 1+x+y) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), line (1+x*e) (1+y*e) e =
      exp (logBlock x y e) / ((1+x+y)*e*(1-(2+x+y)*e)) := by
  filter_upwards [block_value x y,self_mem_nhdsWithin,positive_factor (-2-x-y)] with e he p z
  have r : 0 < e := p
  have v : (1+x+y)*e ≠ 0 := by positivity
  rw [line,he,
    show 1+x*e+(1+y*e)-(2-e)=(1+x+y)*e by ring,
    show 2-e-(1+x*e)=1+(-1-x)*e by ring,show 2-e-(1+y*e)=1+(-1-y)*e by ring,
    show 4-2*e-(1+x*e)-(1+y*e)=(1+(-2-x-y)*e)+1 by ring,
    add_comm 1 ((1+x+y)*e),Gamma_add_one v]
  have q : 1+(-2-x-y)*e = 1-(2+x+y)*e := by ring
  rw [Gamma_add_one z.ne',← q]
  have cancel (a b c i j k u v : ℝ) (hu : u ≠ 0) :
      a*b*c/(i*j*(v*k)) = u*a*b*c/(i*j*k)/(u*v) := by
    rw [div_div,show i*j*k*(u*v)=u*(i*j*(v*k)) by ring,
      show u*a*b*c=u*(a*b*c) by ring,mul_div_mul_left _ _ hu]
  exact cancel _ _ _ _ _ _ _ _ v

end
end Theory.PlaneWave.Diagram
