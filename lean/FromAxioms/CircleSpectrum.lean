import FromAxioms.ContinuousSpin

/-!
# The null translations distinguish the radius

The Fourier variables of the two real translations form a plane.
For a packet on the circle of radius r its spectral measure is supported
there. Polarization also separates coefficients between different packets.
-/

namespace FromAxioms.CircleSpectrum
open MeasureTheory Filter ContinuousSpin ComplexConjugate
open scoped ENNReal ContinuousSpin
noncomputable section

def freq (r : ℝ) (z : Circle) := (r:ℂ) * (z:ℂ)

theorem freq_cont (r : ℝ) : Continuous (freq r) :=
  continuous_const.mul continuous_subtype_val

theorem freq_norm {r : ℝ} (hr : 0 ≤ r) (z : Circle) : ‖freq r z‖ = r := by
  rw [freq,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

def density (f : Fiber) (p : Circle) : ℝ≥0∞ := ENNReal.ofReal (‖f p‖^2)

theorem measurable (f : Fiber) : Measurable (density f) :=
  ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable f).norm.measurable.pow_const 2)

theorem finite (f : Fiber) : ∫⁻ z, density f z ∂σ ≠ ∞ := by
  have h : MemLp (⇑f) (↑(2:ℕ)) σ := by simpa using Lp.memLp f
  have i := h.integrable_norm_pow (by norm_num)
  exact (lintegral_ofReal_ne_top_iff_integrable i.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr i

def distribution (r : ℝ) (f : Fiber) := (σ.withDensity (density f)).map (freq r)

instance (r : ℝ) (f : Fiber) : IsFiniteMeasure (distribution r f) := by
  let : IsFiniteMeasure (σ.withDensity (density f)) := isFiniteMeasure_withDensity (finite f)
  unfold distribution
  infer_instance

def dual (L : StrongDual ℝ ℂ) : ℂ := L 1 - L Complex.I * Complex.I

theorem dual_apply (L : StrongDual ℝ ℂ) (r : ℝ) (z : Circle) :
    L (freq r z) = r * (dual L * (z:ℂ)).re := by
  have d : freq r z = r • (((z:ℂ).re) • (1:ℂ) + ((z:ℂ).im) • Complex.I) := by
    simp [freq,Complex.real_smul]
  rw [d,map_smul,map_add,map_smul,map_smul,dual]
  simp only [smul_eq_mul]
  congr 1
  simp [Complex.mul_re]
  ring

theorem characteristic (r : ℝ) (s : Bool) (f : Fiber) (L : StrongDual ℝ ℂ) :
    charFunDual (distribution r f) L = inner ℂ f (D r s (shear (dual L)) f) := by
  have c : Continuous (fun x => Complex.exp (↑(L x) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  rw [charFunDual_apply,distribution,integral_map (freq_cont r).measurable.aemeasurable
    c.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul (measurable f)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shear_ae r s (dual L) f] with z h
  rw [h,← smul_eq_mul _ (f z),inner_smul_right,dual_apply,inner_self_eq_norm_sq_to_K,
    density,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,mul_comm]
  rfl

theorem add (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (L : StrongDual ℝ ℂ) :
    charFunDual (μ + ν) L = charFunDual μ L + charFunDual ν L := by
  simp only [charFunDual_apply]
  have h (ρ : Measure ℂ) [IsFiniteMeasure ρ] :
      Integrable (fun x => Complex.exp (↑(L x) * Complex.I)) ρ := by
    have c : Continuous (fun x => Complex.exp (↑(L x) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
    exact (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
      (ae_of_all _ fun x => by simp [Complex.norm_exp])
  exact integral_add_measure (h _) (h _)

theorem restrict_radius {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ne : r ≠ t)
    (f g u v : Fiber)
    (h : distribution r f + distribution t u = distribution r g + distribution t v) :
    ∀ᵐ z ∂σ, ‖f z‖ = ‖g z‖ := by
  have inj : Function.Injective (freq r) := by
    intro x y h
    exact Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h)
  have emb := (freq_cont r).measurableEmbedding inj
  have eq : σ.withDensity (density f) = σ.withDensity (density g) := by
    ext S hs
    have me := emb.measurableSet_image' hs
    have empty : freq t ⁻¹' (freq r '' S) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨x,_,e⟩
      exact ne ((freq_norm hr.le x).symm.trans ((congrArg norm e).trans (freq_norm ht z)))
    have a := congrArg (fun μ : Measure ℂ => μ (freq r '' S)) h
    simpa only [Measure.add_apply,distribution,Measure.map_apply (freq_cont r).measurable me,
      Measure.map_apply (freq_cont t).measurable me,Set.preimage_image_eq _ inj,
      empty,measure_empty,add_zero] using a
  filter_upwards [(withDensity_eq_iff (measurable f).aemeasurable (measurable g).aemeasurable
    (finite f)).mp eq] with z e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp e)

theorem reverse (r : ℝ) (s : Bool) (u : ℂ) (f g : Fiber) :
    inner ℂ g (D r s (shear u) f) = conj (inner ℂ f (D r s (shear (-u)) g)) := by
  rw [inner_conj_symm,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shear_ae r s u f,shear_ae r s (-u) g] with z a b
  rw [a,b,RCLike.inner_apply',RCLike.inner_apply']
  simp only [neg_mul,Complex.neg_re,mul_neg,Complex.ofReal_neg,map_mul,
    ← Complex.exp_conj,map_neg,Complex.conj_ofReal,Complex.conj_I,neg_neg]
  ring

/-- Coefficients on different circles cannot coincide unless they vanish.
The second radius may be zero, covering the trivial null translations. -/
theorem separate {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ne : r ≠ t) (s b : Bool)
    (f g x y : Fiber)
    (h : ∀ u, inner ℂ f (D r s (shear u) g) = inner ℂ x (D t b (shear u) y)) :
    ∀ᵐ z ∂σ, inner ℂ (f z) (g z) = 0 := by
  have flip (u) : inner ℂ g (D r s (shear u) f) = inner ℂ y (D t b (shear u) x) := by
    rw [reverse,reverse t b u,h]
  have aux (c : ℂ) : ∀ᵐ z ∂σ, ‖f z + c • g z‖ = ‖f z - c • g z‖ := by
    have e : distribution r (f + c • g) + distribution t (x - c • y) =
        distribution r (f - c • g) + distribution t (x + c • y) := by
      apply Measure.ext_of_charFunDual
      funext L
      rw [add,add,characteristic r s,characteristic t b,characteristic r s,characteristic t b]
      simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,h,flip]
      ring
    filter_upwards [restrict_radius hr ht ne _ _ _ _ e,Lp.coeFn_add f (c • g),
      Lp.coeFn_sub f (c • g),Lp.coeFn_smul c g] with z hz ha hs hc
    simpa only [ha,hs,hc,Pi.add_apply,Pi.sub_apply,Pi.smul_apply] using hz
  filter_upwards [aux 1,aux (RCLike.I : ℂ)] with z a b
  rw [one_smul] at a
  rw [inner_eq_sum_norm_sq_div_four,a,b]
  ring

/-- Rotations move any circle point to any other. If the first packet
vanishes against every translate of a nonzero packet, it is zero. -/
theorem disjoint {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ne : r ≠ t)
    (s b : Bool) (v w x y : Fiber) (nw : w ≠ 0)
    (h : ∀ A, inner ℂ v (D r s A w) = inner ℂ x (D t b A y)) : v = 0 := by
  have point (a : Circle) : ∀ᵐ z ∂σ, v z = 0 ∨ w (a*z) = 0 := by
    obtain ⟨A,rfl⟩ := spin_onto a
    have e := separate hr ht ne s b v (D r s A w) x (D t b A y) (by
      intro u
      simpa only [map_mul,Module.End.mul_apply] using h (shear u * A))
    filter_upwards [e,D_ae r s A w] with z hz he
    have np : phase r s A z ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero)
    rw [he,RCLike.inner_apply',mul_eq_zero,map_eq_zero,mul_eq_zero] at hz
    exact hz.imp_right (fun e => e.resolve_left np)
  have me : MeasurableSet {p : Circle × Circle | v p.2 = 0 ∨ w (p.1*p.2) = 0} :=
    (((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
      (measurableSet_singleton 0)).union
      (((Lp.stronglyMeasurable w).measurable.comp (measurable_fst.mul measurable_snd))
        (measurableSet_singleton 0))
  have all : ∀ᵐ z ∂σ, ∀ᵐ a ∂σ, v z = 0 ∨ w (a*z) = 0 :=
    (Measure.ae_ae_comm me).mp (ae_of_all σ point)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 σ).symm
  filter_upwards [all] with z hz
  by_contra e
  apply nw
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 σ).symm
  filter_upwards [(measurePreserving_mul_left σ z⁻¹).quasiMeasurePreserving.ae hz] with a ha
  have d := ha.resolve_left e
  change w a = 0
  simpa only [mul_comm (z⁻¹*a) z,mul_inv_cancel_left] using d

theorem cyclic {r : ℝ} (hr : 0 < r) (s : Bool) : SpinIrrep.Cyclic (k := Wigner.lightRay) (V := Fiber)
    (D r s) := by
  intro v w nw h
  exact disjoint hr le_rfl hr.ne' s false v w 0 0 nw (fun A => by rw [h,inner_zero_left])

end
end FromAxioms.CircleSpectrum
