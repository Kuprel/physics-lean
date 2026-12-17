import FromAxioms.ModularStrip

/-!
# Analytic rapidity regulator

A Gaussian centered halfway between the two edges of the modular strip
has conjugate boundary values. This choice puts the regulated Weyl
operators themselves in the half-line algebra. Translating rapidity
by any fixed real amount preserves the limit.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open ModularStrip

def area (n : ℕ) := ((n:ℝ)+1)⁻¹

theorem area_pos (n : ℕ) : 0 < area n := by unfold area; positivity

theorem area_limit : Tendsto area atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall area_pos⟩
  exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def gaussian (n : ℕ) (w : ℂ) :=
  exp (-(area n : ℂ) * (w - (↑(π / 4 : ℝ) * I))^2)

theorem gaussian_norm (n : ℕ) (w : ℂ) :
    ‖gaussian n w‖ = Real.exp (area n * ((w.im - π/4)^2 - w.re^2)) := by
  rw [gaussian,norm_exp]
  congr 1
  simp only [pow_two,mul_re,mul_im,neg_re,neg_im,sub_re,sub_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

theorem gaussian_bound (n : ℕ) (w : ℂ) (h : w.im ∈ Icc (0:ℝ) (π/2)) :
    ‖gaussian n w‖ ≤ Real.exp ((π/4)^2) := by
  rw [gaussian_norm,Real.exp_le_exp]
  have ha : area n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have k : (w.im - π/4)^2 ≤ (π/4)^2 := by
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg w.re)).trans k)
    (area_pos n).le).trans (mul_le_of_le_one_left (sq_nonneg _) ha)

theorem gaussian_tendsto (w : ℂ) :
    Tendsto (fun n => gaussian n w) atTop (𝓝 1) := by
  have h := (area_limit.mono_right nhdsWithin_le_nhds).ofReal
  simpa [gaussian] using
    (h.neg.mul_const ((w - (↑(π / 4 : ℝ) * I))^2)).cexp

theorem gaussian_mem (a : ℝ) (n : ℕ) :
    MemLp (fun r : ℝ => gaussian n ((r:ℂ)+a)) 2 volume := by
  have h : Continuous (fun r : ℝ => gaussian n ((r:ℂ)+a)) := by unfold gaussian; fun_prop
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  have i := (measurePreserving_add_right volume a).integrable_comp_of_integrable
    (integrable_exp_neg_mul_sq (mul_pos two_pos (area_pos n)))
  refine (i.const_mul (Real.exp (2*area n*(π/4)^2))).congr ?_
  filter_upwards with r
  simp only [Function.comp_apply,gaussian_norm,add_im,add_re,ofReal_im,ofReal_re,
    pow_two,← Real.exp_add]
  congr 1
  ring

def ray (a : ℝ) (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) := (gaussian_mem a n).toLp _

theorem ray_ae (a : ℝ) (n : ℕ) :
    ⇑(ray a n) =ᵐ[volume] fun r => gaussian n ((r:ℂ)+a) :=
  (gaussian_mem a n).coeFn_toLp

def continued (a : ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  s + (a:ℂ) + ↑(π/2 : ℝ) * z * I

theorem continued_left (n : ℕ) (a s t : ℝ) :
    gaussian n (continued a s (edge t)) =
      gaussian n ((↑(-π*t/2+s : ℝ) : ℂ) + a) := by
  congr 1
  simp only [continued,edge,ofReal_add,ofReal_mul,ofReal_div,ofReal_neg,ofReal_ofNat]
  linear_combination ((π : ℂ)*t/2) * I_sq

theorem continued_right (n : ℕ) (a s t : ℝ) :
    gaussian n (continued a s (1+edge t)) =
      conj (gaussian n ((↑(-π*t/2+s : ℝ) : ℂ) + a)) := by
  rw [gaussian,gaussian,← exp_conj,map_mul,map_neg,map_pow,map_sub,map_mul,conj_I]
  simp only [map_add,conj_ofReal]
  congr 3
  simp only [continued,edge,ofReal_add,ofReal_mul,ofReal_div,ofReal_neg,ofReal_ofNat]
  linear_combination ((π : ℂ)*t/2) * I_sq

theorem continued_bound (n : ℕ) (a s : ℝ) {z : ℂ} (hz : z ∈ strip) :
    ‖gaussian n (continued a s z)‖ ≤ Real.exp ((π/4)^2) := by
  change z.re ∈ Icc (0:ℝ) 1 at hz
  apply gaussian_bound
  have e : (continued a s z).im = π/2 * z.re := by simp [continued]
  rw [e]
  exact ⟨mul_nonneg (by positivity) hz.1,mul_le_of_le_one_right (by positivity) hz.2⟩

end
end FromAxioms.NullStress
