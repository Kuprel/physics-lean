import math.SpectralCharacters

/-!
# Multipliers and separation on the light front

A measurable real phase gives a unitary, with its inverse implemented
by the negative phase. Translations separate wave functions whenever
their momentum coordinates give a measurable embedding.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d e : X → ℝ} {f g : Lp ℂ 2 μ}

def unit (t : ℝ) : ℂ := exp (t * I)

@[simp] theorem unit_norm (t : ℝ) : ‖unit t‖ = 1 := by simp [unit,norm_exp]

theorem unit_add (s t : ℝ) : unit (s+t) = unit s * unit t := by
  simp [unit,add_mul,exp_add]

theorem unit_neg (s : ℝ) : unit (-s) * unit s = 1 := by
  rw [← unit_add,neg_add_cancel]
  simp [unit]

theorem unit_mem (h : Measurable d) (f : Lp ℂ 2 μ) :
    MemLp (fun x => unit (d x) * f x) 2 μ :=
  (Lp.memLp f).of_le
    (((show Continuous unit by unfold unit; fun_prop).measurable.comp h).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (ae_of_all _ fun _ => by rw [norm_mul,unit_norm,one_mul])

def phaseMap (h : Measurable d) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (unit_mem h f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(unit_mem h (f+g)).coeFn_toLp,Lp.coeFn_add f g,
      Lp.coeFn_add ((unit_mem h f).toLp _) ((unit_mem h g).toLp _),
      (unit_mem h f).coeFn_toLp,(unit_mem h g).coeFn_toLp] with x a b c i j
    simp only [a,b,c,Pi.add_apply,i,j,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(unit_mem h (c • f)).coeFn_toLp,Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((unit_mem h f).toLp _),(unit_mem h f).coeFn_toLp] with x a b i j
    simp only [RingHom.id_apply,a,b,i,j,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  norm_map' f := by
    change ‖(unit_mem h f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp,Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (unit_mem h f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (ae_of_all _ fun _ => by rw [norm_mul,unit_norm,one_mul])

theorem phaseMap_ae (h : Measurable d) (f : Lp ℂ 2 μ) :
    ⇑(phaseMap h f) =ᵐ[μ] fun x => unit (d x) * f x := (unit_mem h f).coeFn_toLp

theorem cancel (h : Measurable d) (j : Measurable e) (r : ∀ x, e x = -d x)
    (f : Lp ℂ 2 μ) : phaseMap j (phaseMap h f) = f := by
  apply Lp.ext
  filter_upwards [phaseMap_ae j (phaseMap h f),phaseMap_ae h f] with x a b
  rw [a,b,r,← mul_assoc,unit_neg,one_mul]

def rotate (h : Measurable d) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := (phaseMap h).toLinearMap
  invFun := phaseMap h.neg
  left_inv := cancel h h.neg (fun _ => rfl)
  right_inv := cancel h.neg h (fun _ => (neg_neg _).symm)
  norm_map' := (phaseMap h).norm_map

theorem rotate_ae (h : Measurable d) (f : Lp ℂ 2 μ) :
    ⇑(rotate h f) =ᵐ[μ] fun x => unit (d x) * f x := phaseMap_ae h f

theorem rotate_add (h : Measurable d) (k : Measurable e) (f : Lp ℂ 2 μ) :
    rotate (h.add k) f = rotate h (rotate k f) := by
  apply Lp.ext
  filter_upwards [rotate_ae (h.add k) f,rotate_ae h (rotate k f),rotate_ae k f] with x a b c
  simp only [a,b,c,Pi.add_apply,unit_add,mul_assoc]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] {q : X → P}

theorem characteristic (hq : MeasurableEmbedding q) (f : Lp ℂ 2 μ) (L : StrongDual ℝ P) :
    charFunDual ((SpectralCharacters.distribution f).map q) L =
      ⟪f,rotate (L.continuous.measurable.comp hq.measurable) f⟫_ℂ := by
  rw [charFunDual_apply,hq.integral_map,
    SpectralCharacters.distribution,integral_withDensity_eq_integral_toReal_smul
    (SpectralCharacters.measurable_weight f) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rotate_ae (L.continuous.measurable.comp hq.measurable) f] with x a
  rw [a,← smul_eq_mul _ (f x),inner_smul_right,inner_self_eq_norm_sq_to_K,
    SpectralCharacters.weight,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,
    Complex.ofReal_pow,mul_comm]
  rfl

variable [CompleteSpace P] [SecondCountableTopology P]

theorem separate (hq : MeasurableEmbedding q)
    (h : ∀ L : StrongDual ℝ P, ⟪f,rotate (L.continuous.measurable.comp hq.measurable) g⟫_ℂ = 0) :
    ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0 := by
  have b (L : StrongDual ℝ P) : ⟪g,rotate (L.continuous.measurable.comp hq.measurable) f⟫_ℂ = 0 := by
    let A := L.continuous.measurable.comp hq.measurable
    let B := (-L).continuous.measurable.comp hq.measurable
    have k : rotate B (rotate A f) = f := cancel A B (fun _ => rfl) _
    rw [← (rotate B).inner_map_map,k,← inner_conj_symm,h (-L),map_zero]
  have aux (c : ℂ) : ∀ᵐ x ∂μ, ‖f x + c • g x‖ = ‖f x - c • g x‖ := by
    have e : SpectralCharacters.distribution (f+c • g) =
        SpectralCharacters.distribution (f-c • g) := by
      apply hq.map_injective
      apply Measure.ext_of_charFunDual
      funext L
      simp only [characteristic hq,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,h,b]
      ring
    filter_upwards [(withDensity_eq_iff (SpectralCharacters.measurable_weight _).aemeasurable
      (SpectralCharacters.measurable_weight _).aemeasurable (SpectralCharacters.finite _)).mp e,
      Lp.coeFn_add f (c • g),Lp.coeFn_sub f (c • g),Lp.coeFn_smul c g] with x hx a d m
    have r := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hx)
    simpa only [a,d,Pi.add_apply,Pi.sub_apply,m,Pi.smul_apply] using r
  filter_upwards [aux 1,aux (RCLike.I : ℂ)] with x p r
  rw [one_smul] at p
  have z : ⟪f x,g x⟫_ℂ = 0 := by
    rw [inner_eq_sum_norm_sq_div_four,p,r]
    ring
  simpa [RCLike.inner_apply,or_comm] using z

end

end
end Theory.LightFront
