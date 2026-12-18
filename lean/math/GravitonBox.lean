import math.BoxMoments

/-!
# Dimension-shifted scalar boxes for the all-plus one-loop amplitude

Compute the finite term of the μ⁸ box in the Euclidean region. Common
coupling, phase, i and (4π) factors are stripped from the amplitude.
-/
namespace Theory.GravitonBox
noncomputable section
open Real MeasureTheory Filter Set Topology

theorem add {F G : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)) :
    volume3 (fun a b c => F a b c + G a b c) = volume3 F + volume3 G := by
  have f (a b : ℝ) : Continuous (F a b) :=
    hf.comp (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)
  have g (a b : ℝ) : Continuous (G a b) :=
    hg.comp (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)
  have h {H : ℝ → ℝ → ℝ → ℝ}
      (he : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)) :
      Continuous (fun p : ℝ × ℝ => ∫ c in (0:ℝ)..1, H p.1 p.2 c) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => H p.1 p.2)
      (he.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)) _ _
  have h1 {H : ℝ × ℝ → ℝ} (e : Continuous H) (a : ℝ) :
      Continuous (fun b => H (a,b)) :=
    e.comp (show Continuous (fun b : ℝ => (a,b)) by fun_prop)
  have h2 {H : ℝ × ℝ → ℝ} (e : Continuous H) :
      Continuous (fun a => ∫ b in (0:ℝ)..1, H (a,b)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a b => H (a,b)) e _ _
  unfold volume3
  simp_rw [intervalIntegral.integral_add ((f _ _).intervalIntegrable _ _)
    ((g _ _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_add ((h1 (h hf) _).intervalIntegrable _ _)
    ((h1 (h hg) _).intervalIntegrable _ _)]
  exact intervalIntegral.integral_add ((h2 (h hf)).intervalIntegrable _ _)
    ((h2 (h hg)).intervalIntegrable _ _)

def integral (s t ε : ℝ) :=
  volume3 fun a b c => a*(1-a)*|crossTerm s t a b c|^((2:ℝ)-ε)

theorem value (s t : ℝ) : integral s t 0 = (2*s^2+s*t+2*t^2)/2520 := by
  have e (a b c : ℝ) :
      a*(1-a)*|crossTerm s t a b c|^((2:ℝ)-0) =
      (s^2 * term 5 1 2 0 a b c + 2*s*t * term 3 3 1 1 a b c) +
        t^2 * term 1 5 0 2 a b c := by
    rw [sub_zero,rpow_two,sq_abs]
    unfold crossTerm term monomial
    ring
  rw [integral,funext fun a => funext fun b => funext (e a b)]
  have c1 : Continuous (fun p : ℝ × ℝ × ℝ => s^2 * term 5 1 2 0 p.1 p.2.1 p.2.2) :=
    by unfold term monomial; fun_prop
  have c2 : Continuous (fun p : ℝ × ℝ × ℝ => 2*s*t * term 3 3 1 1 p.1 p.2.1 p.2.2) :=
    by unfold term monomial; fun_prop
  have c3 : Continuous (fun p : ℝ × ℝ × ℝ => t^2 * term 1 5 0 2 p.1 p.2.1 p.2.2) :=
    by unfold term monomial; fun_prop
  rw [add (F := fun a b c => s^2*term 5 1 2 0 a b c + 2*s*t*term 3 3 1 1 a b c)
    (G := fun a b c => t^2 * term 1 5 0 2 a b c) (c1.add c2) c3,
    add (F := fun a b c => s^2*term 5 1 2 0 a b c)
      (G := fun a b c => 2*s*t * term 3 3 1 1 a b c) c1 c2,factored,factored,factored]
  norm_num [Nat.factorial]
  ring

theorem continuation (s t : ℝ) : ContinuousAt (integral s t) 0 := by
  let f (ε : ℝ) :=
    volume3 fun a b c => a*(1-a)*|crossTerm s t a b c|^(max (2-ε) 1)
  have hc : Continuous f := by
    unfold f volume3
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry crossTerm
    exact Continuous.mul (by fun_prop) (Continuous.rpow (by fun_prop) (by fun_prop)
      (fun _ => Or.inr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))
  refine hc.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1)] with ε he
  unfold integral f
  rw [max_eq_left (by linarith : 1 ≤ 2-ε)]

def factor (ε : ℝ) := -ε*(1-ε)*(2-ε)*(3-ε)*Gamma (ε-2)

theorem factor_limit : Tendsto factor (𝓝[>] 0) (𝓝 (-3)) := by
  have h := (Real.differentiableAt_Gamma (s := 1) (by intro m; bound)).continuousAt.tendsto
  have l : Tendsto (fun ε : ℝ => ε+1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).add_const 1
  have t := ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).sub_const
    3).mul (h.comp l)
  rw [zero_sub,Gamma_one,mul_one] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hε he
  have ha : 0 < ε := hε
  have hb : ε < 1 := he.2
  have e := Gamma_add_one (by linarith : ε-2 ≠ 0)
  have g := Gamma_add_one (by linarith : ε-1 ≠ 0)
  rw [show ε-2+1 = ε-1 by ring] at e
  rw [sub_add_cancel,e] at g
  simp only [Function.comp_apply,id_eq,Gamma_add_one ha.ne',g,factor]
  ring

def box (s t ε : ℝ) := factor ε * integral s t ε
def polynomial (s t : ℝ) := -(2*s^2+s*t+2*t^2)/840

theorem finite (s t : ℝ) : Tendsto (box s t) (𝓝[>] 0) (𝓝 (polynomial s t)) := by
  have h := factor_limit.mul (continuation s t).continuousWithinAt.tendsto
  rw [value,show -3*((2*s^2+s*t+2*t^2)/2520) = polynomial s t by unfold polynomial; ring] at h
  exact h

theorem all_plus {s t u : ℝ} (h : s+t+u = 0) :
    polynomial s t + polynomial t u + polynomial u s = -(s^2+t^2+u^2)/240 := by
  unfold polynomial
  linear_combination -(s+t+u)/1680 * h

end
end Theory.GravitonBox
