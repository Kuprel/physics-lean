import math.LightFrontPhase

/-!
# A quantum clock with a single return probability

A positive continuous energy variable has an exponential distribution
in the initial state. Each energy evolves by a unit phase. The squared
overlap with the initial state distinguishes positive proper times.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open LightFront MeasureTheory Set
open scoped InnerProductSpace

def energies : Measure ℝ := volume.restrict (Ioi 0)
abbrev Space := Lp ℂ 2 energies

def packet (x : ℝ) := (Real.exp (-x/2) : ℂ)

theorem density (x : ℝ) : ‖packet x‖^2 = Real.exp (-x) := by
  rw [packet,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),sq,
    ← Real.exp_add]
  congr 1
  ring

theorem finite : MemLp packet 2 energies := by
  have a : Continuous packet := by unfold packet; fun_prop
  rw [memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable]
  simp_rw [density]
  change IntegrableOn (fun x => Real.exp (-x)) (Ioi 0) volume
  simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi
    (by norm_num : (-1:ℝ) < 0) 0)

def start : Space := finite.toLp packet

theorem measurable (t : ℝ) : Measurable (fun x : ℝ => -t*x) := by fun_prop

def advance (t : ℝ) : Space ≃ₗᵢ[ℂ] Space := rotate (measurable t)

theorem flow (t s : ℝ) (v : Space) :
    advance (t+s) v = advance t (advance s v) := by
  unfold advance
  apply Lp.ext
  filter_upwards [rotate_ae (measurable (t+s)) v,rotate_ae (measurable s) v,
    rotate_ae (measurable t) (rotate (measurable s) v)] with x a b c
  rw [a,c,b,← mul_assoc,← unit_add]
  congr 2
  ring

theorem reset (v : Space) : advance 0 v = v :=
  (advance 0).injective (by rw [← flow,zero_add])

def returned (t : ℝ) := ‖⟪start,advance t start⟫_ℂ‖^2

theorem overlap (t : ℝ) :
    ⟪start,advance t start⟫_ℂ = (1 + (t:ℂ)*Complex.I)⁻¹ := by
  let a := -(1 + (t:ℂ)*Complex.I)
  have h : a.re < 0 := by simp [a]
  have d : (∫ x : ℝ in Ioi 0, Complex.exp (a*x)) = (1 + (t:ℂ)*Complex.I)⁻¹ := by
    rw [integral_exp_mul_complex_Ioi h]
    rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    unfold a
    rw [neg_div_neg_eq,one_div]
  rw [← d,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rotate_ae (measurable t) start,finite.coeFn_toLp] with x b c
  change ⟪start x,rotate (measurable t) start x⟫_ℂ = _
  change start x = packet x at c
  rw [b,← smul_eq_mul _ (start x),inner_smul_right,inner_self_eq_norm_sq_to_K,c,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,density,Complex.ofReal_exp,LightFront.unit,
    ← Complex.exp_add]
  congr 1
  unfold a
  push_cast
  ring

theorem normalized (t : ℝ) : ‖advance t start‖ = 1 := by
  have e := overlap 0
  rw [reset,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_zero,zero_mul,add_zero,inv_one,← Complex.ofReal_pow] at e
  rw [(advance t).norm_map]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact_mod_cast e)

theorem probability (t : ℝ) : returned t = (1+t^2)⁻¹ := by
  rw [returned,overlap,norm_inv,inv_pow,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,sq]

theorem recover (t : ℝ) : (returned t)⁻¹ - 1 = t^2 := by
  rw [probability,inv_inv,add_sub_cancel_left]

end
end Theory.ThermalSphere.Clocks
