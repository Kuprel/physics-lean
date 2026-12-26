import math.CyclicIsometry

/-!
# Fourier characters span L² of a finite measure

Both the measure and its support are arbitrary. If a function is orthogonal
to all the characters, adding or subtracting a constant gives the same
spectral measure. Two choices of phase then force that function to vanish.
-/

namespace Theory.SpectralCharacters
open MeasureTheory Filter ComplexConjugate CyclicIsometry
open scoped ENNReal InnerProductSpace
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def e (L : StrongDual ℝ X) (x : X) := Complex.exp (↑(L x) * Complex.I)

theorem continuous_e (L : StrongDual ℝ X) : Continuous (e L) := by unfold e; fun_prop

theorem unit (L : StrongDual ℝ X) (x : X) : ‖e L x‖ = 1 := by simp [e, Complex.norm_exp]

theorem e_add (L K : StrongDual ℝ X) (x : X) : e (L + K) x = e L x * e K x := by
  simp [e, add_mul, Complex.exp_add]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem mem (L : StrongDual ℝ X) (f : Lp ℂ 2 μ) : MemLp (fun x => e L x * f x) 2 μ :=
  (Lp.memLp f).of_le ((continuous_e L).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => by rw [norm_mul,unit,one_mul])

def rotate (L : StrongDual ℝ X) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (mem L f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mem L (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((mem L f).toLp _) ((mem L g).toLp _),
      (mem L f).coeFn_toLp, (mem L g).coeFn_toLp] with x a b c d k
    simp only [a,b,c,Pi.add_apply,d,k,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(mem L (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mem L f).toLp _), (mem L f).coeFn_toLp] with x a b d k
    simp only [RingHom.id_apply,a,b,d,Pi.smul_apply,k,smul_eq_mul,mul_left_comm]
  norm_map' f := by
    change ‖(mem L f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp,Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (mem L f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (ae_of_all _ fun x => by rw [norm_mul,unit,one_mul])

theorem rotate_ae (L : StrongDual ℝ X) (f : Lp ℂ 2 μ) :
    ⇑(rotate L f) =ᵐ[μ] fun x => e L x * f x := (mem L f).coeFn_toLp

section
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]

def weight (f : Lp ℂ 2 μ) (x : X) := ENNReal.ofReal (‖f x‖ ^ 2)

theorem measurable_weight (f : Lp ℂ 2 μ) : Measurable (weight f) :=
  ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable f).norm.measurable).pow_const 2)

theorem finite (f : Lp ℂ 2 μ) : ∫⁻ x, weight f x ∂μ ≠ ∞ := by
  have h : MemLp (⇑f) (↑(2:ℕ)) μ := by simpa using Lp.memLp f
  have i := h.integrable_norm_pow (by norm_num)
  exact (lintegral_ofReal_ne_top_iff_integrable i.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr i

def distribution (f : Lp ℂ 2 μ) := μ.withDensity (weight f)

instance (f : Lp ℂ 2 μ) : IsFiniteMeasure (distribution f) :=
  isFiniteMeasure_withDensity (finite f)

end

theorem characteristic (f : Lp ℂ 2 μ) (L : StrongDual ℝ X) :
    charFunDual (distribution f) L = inner ℂ f (rotate L f) := by
  rw [charFunDual_apply, distribution, integral_withDensity_eq_integral_toReal_smul
    (measurable_weight f) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rotate_ae L f] with x a
  rw [a, ← smul_eq_mul _ (f x), inner_smul_right, inner_self_eq_norm_sq_to_K, weight,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul, Complex.ofReal_pow, mul_comm]
  rfl

variable [IsFiniteMeasure μ]

def vec (μ : Measure X) [IsFiniteMeasure μ] (L : StrongDual ℝ X) : Lp ℂ 2 μ :=
  rotate L (Lp.const 2 μ (1:ℂ))

theorem vec_ae (L : StrongDual ℝ X) : ⇑(vec μ L) =ᵐ[μ] e L := by
  filter_upwards [rotate_ae L (Lp.const 2 μ (1:ℂ)), Lp.coeFn_const 2 μ (1:ℂ)] with x h k
  simp only [vec,h,k,Function.const_apply,mul_one]

theorem rotate_vec (K L : StrongDual ℝ X) : rotate K (vec μ L) = vec μ (K+L) := by
  apply Lp.ext
  filter_upwards [rotate_ae K (vec μ L), vec_ae (μ := μ) L, vec_ae (μ := μ) (K+L)]
    with x a b c
  rw [a,b,c,e_add]

theorem gram (K L : StrongDual ℝ X) :
    inner ℂ (vec μ K) (vec μ L) = charFunDual μ (L-K) := by
  rw [L2.inner_def,charFunDual_apply]
  apply integral_congr_ae
  filter_upwards [vec_ae (μ := μ) K, vec_ae (μ := μ) L] with x a b
  simp [a,b,e,RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add,add_mul,sub_eq_add_neg]

variable [SecondCountableTopology X] [CompleteSpace X]

theorem total : Total (vec μ) := by
  intro f hf
  let v := Lp.const 2 μ (1:ℂ)
  have a (L : StrongDual ℝ X) : inner ℂ f (rotate L v) = 0 := by
    rw [← inner_conj_symm, show inner ℂ (rotate L v) f = 0 from hf L, map_zero]
  have b (L : StrongDual ℝ X) : inner ℂ v (rotate L f) = 0 := by
    have r : rotate (-L) (rotate L f) = f := by
      apply Lp.ext
      filter_upwards [rotate_ae (-L) (rotate L f),rotate_ae L f] with x h k
      simp [h,k,e,← mul_assoc,← Complex.exp_add]
    rw [← (rotate (-L)).inner_map_map, r]
    exact hf (-L)
  have same (c : ℂ) : ∀ᵐ x ∂μ, ‖f x + c‖ = ‖f x - c‖ := by
    have eq : distribution (f + c • v) = distribution (f - c • v) := by
      apply Measure.ext_of_charFunDual
      funext L
      simp only [characteristic,map_add,map_smul,map_sub,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,a,b]
      ring
    filter_upwards [(withDensity_eq_iff (measurable_weight _).aemeasurable
      (measurable_weight _).aemeasurable (finite _)).mp eq, Lp.coeFn_add f (c • v),
      Lp.coeFn_sub f (c • v), Lp.coeFn_smul c v, Lp.coeFn_const 2 μ (1:ℂ)] with x h d g u w
    have p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h)
    simpa only [d,g,Pi.add_apply,Pi.sub_apply,u,Pi.smul_apply,v,w,Function.const_apply,
      smul_eq_mul,mul_one] using p
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [same 1,same (RCLike.I : ℂ)] with x p q
  have t : inner ℂ (f x) 1 = 0 := by
    rw [inner_eq_sum_norm_sq_div_four, smul_eq_mul, mul_one,p,q]
    ring
  simpa [RCLike.inner_apply] using t

end
end Theory.SpectralCharacters
