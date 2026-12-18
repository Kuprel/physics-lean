import math.PhotonDamping

/-!
# Scalar pairings on the null shell and in spacetime

For a positive regulator the entire pairing is absolutely integrable.
Fubini therefore identifies the spacetime integral with the product
of the two Fourier tests on opposite sheets of the null cone.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open MeasureTheory SpinFrame Matrix Filter Topology
open scoped SchwartzMap Real ComplexConjugate

def data (f g : Scalar) (p : Point) :=
  symbol f (-(cone p)) * symbol g (cone p)

theorem char_norm (q x : Four) : ‖character q x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem char_sub (q x y : Four) :
    character q (y-x) = character (-q) x * character q y := by
  simp only [character,Matrix.mulVec_sub,dotProduct_sub,neg_dotProduct,
    Complex.ofReal_neg,Complex.ofReal_sub,← Complex.exp_add]
  congr 1
  ring

def joint (ε : ℝ) (f g : Scalar) (x : Four × Four) (p : Point) :=
  f x.1 * g x.2 * ((smooth ε (cone p) : ℂ) * character (cone p) (x.2-x.1))

theorem joint_continuous (ε : ℝ) (f g : Scalar) :
    Continuous (Function.uncurry (joint ε f g)) := by
  have hc := cone_continuous
  have h : Continuous (fun x : Point × Four =>
      cone x.1 ⬝ᵥ (Gauge.metric *ᵥ x.2)) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  have a : Continuous (fun x : Point × Four => character (cone x.1) x.2) :=
    (Complex.continuous_ofReal.comp h |>.mul continuous_const).cexp
  have b : Continuous (fun p : Point => (smooth ε (cone p) : ℂ)) := by
    simp only [smooth,cone_energy]
    fun_prop
  have z : Continuous (fun x : (Four × Four) × Point => (x.2,x.1.2-x.1.1)) := by fun_prop
  have u : Continuous (fun x : Four × Four => f x.1 * g x.2) := by fun_prop
  have c := a.comp z
  simp only [Function.comp_def] at c
  change Continuous (fun x : (Four × Four) × Point =>
    f x.1.1 * g x.1.2 * ((smooth ε (cone x.2) : ℂ) * character (cone x.2) (x.1.2-x.1.1)))
  exact (u.comp continuous_fst).mul ((b.comp continuous_snd).mul c)

theorem joint_integrable {ε : ℝ} (he : 0 < ε) (f g : Scalar) :
    Integrable (Function.uncurry (joint ε f g)) (volume.prod MaxwellPackets.μ) := by
  have u : Integrable (fun x : Four × Four => ‖f x.1‖ * ‖g x.2‖) :=
    f.integrable.norm.mul_prod g.integrable.norm
  have c := joint_continuous ε f g
  apply (u.mul_prod (smooth_integrable he)).mono' c.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry,joint,norm_mul,char_norm,mul_one,Complex.norm_real,smooth,
    Real.norm_of_nonneg (Real.exp_pos _).le,le_refl]

theorem joint_integral (ε : ℝ) (f g : Scalar) (p : Point) :
    (∫ x, joint ε f g x p) = (smooth ε (cone p) : ℂ) * data f g p := by
  rw [data,symbol_integral,symbol_integral,← integral_prod_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [joint,char_sub]
  ring

theorem smear_fourier {ε : ℝ} (he : 0 < ε) (f g : Scalar) :
    (∫ x, smear ε f g x) =
      ∫ p, (smooth ε (cone p) : ℂ) * data f g p ∂MaxwellPackets.μ := by
  let _ : SFinite VacuumModes.quadrant := by unfold VacuumModes.quadrant;infer_instance
  have e (x) : smear ε f g x = ∫ p, joint ε f g x p ∂MaxwellPackets.μ := by
    rw [smear,value,← integral_const_mul]
    rfl
  simp_rw [e]
  rw [integral_integral_swap (joint_integrable he f g)]
  simp_rw [joint_integral]

def conjugate (f : Scalar) : Scalar := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

theorem frequency_reverse (f : Scalar) (q : Four) :
    conj (symbol (conjugate f) q) = symbol f (-q) := by
  rw [symbol_integral,symbol_integral,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change conj (conj (f x) * character q x) = _
  simp [character,← Complex.exp_conj]

theorem restricted (f : Scalar) :
    MemLp (fun p => symbol f (cone p)) 2 MaxwellPackets.μ := by
  have h : Continuous (fun p => symbol f (cone p)) :=
    (spectrum f).continuous.comp (frequency_continuous.comp cone_continuous)
  refine weight_mem.of_le_mul (c := (2*π)^4 * size f) h.aestronglyMeasurable ?_
  filter_upwards [chart_ae] with p hp
  rw [weight,Real.norm_of_nonneg (by positivity),← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : 1 ≤ 1 + ‖p‖) (by decide : 3 ≤ 4))
    (norm_nonneg _)).trans (restriction_estimate f hp)

theorem integrable (f g : Scalar) : Integrable (data f g) MaxwellPackets.μ := by
  have h : MemLp (fun p => symbol f (-(cone p))) 2 MaxwellPackets.μ := by
    simp_rw [← frequency_reverse f]
    exact (restricted (conjugate f)).star
  exact h.integrable_mul (restricted g)

end
end Theory.MaxwellReadings.LightKernel
