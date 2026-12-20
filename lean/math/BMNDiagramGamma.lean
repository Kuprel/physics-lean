import math.BMNDiagramLog
import math.BMNDiagramQuotient

/-!
# The cubic term of log Gamma at one
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real BES Finset

theorem partial_weight {p : ℕ} (hp : 1 < p) :
    Tendsto (fun n : ℕ => ∑ m ∈ range (n+1), weight p m) atTop (𝓝 (zetaSum p)) :=
  (BES.weights hp).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem gamma_error {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (Gamma (1+x))+x*eulerMascheroniConstant -
      (x^2/2*zetaSum 2-x^3/3*zetaSum 3)| ≤ 2*x^4*zetaSum 4 := by
  have a := increment_limit (x := x) (by linarith [(abs_le.mp hx).1])
  have b := (partial_weight (by decide : 1 < 2)).const_mul (x^2/2)
  have c := (partial_weight (by decide : 1 < 3)).const_mul (x^3/3)
  have d := (partial_weight (by decide : 1 < 4)).const_mul (2*x^4)
  apply le_of_tendsto_of_tendsto (a.sub (b.sub c)).abs d
  filter_upwards with n
  simp only [mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => increment_le hx m)

def logFactor (r e : ℝ) := log (Gamma (1+r*e))

theorem logFactor_cubic (r : ℝ) :
    Cubic (logFactor r) 0 (-r*eulerMascheroniConstant)
      (r^2/2*zetaSum 2) (-(r^3)/3*zetaSum 3) := by
  have b := regulator.const_mul (2*r^4*zetaSum 4)
  rw [mul_zero] at b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b
  have u := (regulator.const_mul r).abs
  rw [mul_zero,abs_zero] at u
  filter_upwards [self_mem_nhdsWithin,u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with e he h
  have p : 0 < e := he
  rw [Real.norm_eq_abs,div_sub' (by positivity : e^3 ≠ 0),abs_div,abs_of_pos (by positivity : 0 < e^3),
    div_le_iff₀ (by positivity : 0 < e^3)]
  convert! gamma_error (x := r*e) h using 1
  · congr 1
    unfold logFactor
    ring
  · ring

end
end Theory.PlaneWave.Diagram
