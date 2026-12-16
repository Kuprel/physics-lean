import FromAxioms.GraphTrialError

/-!
# The entropy density and the graph residual

Cyclicity lets the residual tend to zero at large spectral parameter.
The sum of the residual and a simple rational tail controls preparation
error at every scale.
-/

namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x y : H} {M : Algebra H} {r : Param}

def density (M : Algebra H) (a x : H) (r : Param) :=
  1/(1+(r:ℝ)) - ‖(plane M a x r).starProjection (vec x 0)‖^2/(r:ℝ)

theorem res_identity (hx : ‖x‖ = 1) (M : Algebra H) (a : H) (r : Param) :
    residual M a x r = 1/(1+(r:ℝ)) + (r:ℝ)*density M a x r := by
  let K := plane M a x r
  let v := vec x 0
  have e : ‖v‖^2 = ‖K.starProjection v‖^2 + ‖Kᗮ.starProjection v‖^2 :=
    norm_sq_eq_add_norm_sq_projection v K
  rw [starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,
    show ‖v‖ = 1 by simp [v,vec,hx],one_pow] at e
  have hr : 0 < (r:ℝ) := r.property
  change ‖v-K.starProjection v‖^2 = 1/(1+(r:ℝ)) +
    (r:ℝ)*(1/(1+(r:ℝ))-‖K.starProjection v‖^2/(r:ℝ))
  rw [mul_sub,mul_div_cancel₀ _ hr.ne',← add_sub_assoc,← mul_div_assoc,← add_div,
    mul_one,div_self (by positivity)]
  linarith

def level (n : ℕ) : Param := ⟨(n:ℝ)+1, by show (0:ℝ) < (n:ℝ)+1; positivity⟩

theorem levels : Tendsto (fun n => (level n:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem res_vanish (cyc : Cyclic M a) (x : H) :
    Tendsto (fun n => residual M a x (level n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le res_nn,?_⟩
  intro ε hε
  obtain ⟨T,hT⟩ := dense_prep cyc x hε
  have g := (tendsto_const_nhds (x:=‖x-T.val a‖^2)).add (levels.const_div_atTop (‖star T.val x‖^2))
  rw [add_zero] at g
  exact (g.eventually (gt_mem_nhds hT)).mono (fun _ h => lt_of_le_of_lt (minimal T) h)

def error (M : Algebra H) (a x : H) (r : Param) :=
  residual M a x r + 1/(1+(r:ℝ))

theorem err_nn : 0 ≤ error M a x r :=
  add_nonneg res_nn (one_div_nonneg.mpr (add_pos zero_lt_one r.property).le)

theorem err_anti (M : Algebra H) (a x : H) : Antitone (error M a x) := by
  intro p q hpq
  exact add_le_add (res_anti M a x hpq)
    (one_div_le_one_div_of_le (add_pos zero_lt_one p.property) (by gcongr))

theorem err_vanish (cyc : Cyclic M a) (x : H) :
    Tendsto (fun n => error M a x (level n)) atTop (𝓝 0) := by
  have u : Tendsto (fun n => 1+(level n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) levels
  simpa only [error,add_zero] using (res_vanish cyc x).add (u.const_div_atTop 1)
end
end FromAxioms.RelativeGraph
