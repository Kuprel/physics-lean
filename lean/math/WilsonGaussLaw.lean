import math.WilsonThird
import math.WilsonPolar
import math.WilsonField
import math.WilsonSize

/-!
# Gaussian noise for unitary matrices

Let ω be a Gaussian matrix with a density proportional to exp(-c‖n‖²), n = ω/2. The nearest unitary
matrix to 1 + ω is a random unitary matrix. Its law is `kick c`. It is invariant under the inverse
and under conjugation with unitary matrices, and its distance from 1 in L^(2k) is at most a multiple
of k c^(-1/2) (`kick_small`). For a fixed unitary matrix s the nearest unitary matrix to s + ω is s
times such a random matrix (`kick_shift`).
-/

set_option autoImplicit false

namespace Theory.WilsonGaussLaw
open MeasureTheory Function Theory.WilsonThird Theory.WilsonPolar Theory.WilsonCayley
open Theory.WilsonSize Theory.WilsonFrobenius
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The Gaussian law of an inner product space -/

section
variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The constant 2^(d/2), where d is the dimension. -/
def spread : ℝ := 2^(Module.finrank ℝ V / 2 : ℝ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem spread_one : 1 ≤ spread V := Real.one_le_rpow one_le_two (by positivity)

variable {V}

theorem bell_mass {c : ℝ} (hc : 0 < c) :
    ∫⁻ n : V, bell c n = ENNReal.ofReal ((Real.pi/c)^(Module.finrank ℝ V / 2 : ℝ)) := by
  have p : 0 < (Real.pi/c)^(Module.finrank ℝ V / 2 : ℝ) := by positivity
  have e := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) hc
  have i : Integrable fun n : V => Real.exp (-c * ‖n‖^2) := by
    by_contra h
    rw [integral_undef h] at e
    exact p.ne e
  unfold bell
  rw [← ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall fun n =>
    (Real.exp_pos _).le),e]

theorem mass_ne_zero {c : ℝ} (hc : 0 < c) : ∫⁻ n : V, bell c n ≠ 0 := by
  rw [bell_mass hc]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem mass_ne_top {c : ℝ} (hc : 0 < c) : ∫⁻ n : V, bell c n ≠ ∞ := by
  rw [bell_mass hc]
  exact ENNReal.ofReal_ne_top

variable (V) in
/-- The Lebesgue measure with the normalization in which exp(-c‖n‖²) has the integral 1. -/
def flat (c : ℝ) : Measure V := (∫⁻ n : V, bell c n)⁻¹ • volume

theorem flat_haar {c : ℝ} (hc : 0 < c) : (flat V c).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr (mass_ne_top hc))
    (ENNReal.inv_ne_top.mpr (mass_ne_zero hc))

theorem flat_finite {c : ℝ} (hc : 0 < c) : SigmaFinite (flat V c) := by
  have := flat_haar (V := V) hc
  infer_instance

theorem flat_shift {c : ℝ} (hc : 0 < c) : (flat V c).IsAddRightInvariant := by
  have := flat_haar (V := V) hc
  infer_instance

variable (V) in
/-- The Gaussian law with density proportional to exp(-c‖n‖²). -/
def gauss (c : ℝ) : Measure V := (flat V c).withDensity (bell c)

theorem gauss_eq (c : ℝ) :
    gauss V c = (∫⁻ n : V, bell c n)⁻¹ • (volume : Measure V).withDensity (bell c) :=
  withDensity_smul_measure _ _

theorem gauss_prob {c : ℝ} (hc : 0 < c) : IsProbabilityMeasure (gauss V c) := ⟨by
  rw [gauss_eq,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    smul_eq_mul,ENNReal.inv_mul_cancel (mass_ne_zero hc) (mass_ne_top hc)]⟩

theorem gauss_ac (c : ℝ) : gauss V c ≪ volume := by
  rw [gauss_eq]
  exact (withDensity_absolutelyContinuous _ _).smul_left _

/-- The Gaussian law is invariant under linear isometries. -/
theorem gauss_isometry (c : ℝ) (T : V ≃ₗᵢ[ℝ] V) : MeasurePreserving T (gauss V c) (gauss V c) := by
  have m := T.measurePreserving
  refine ⟨m.measurable,Measure.ext fun s hs => ?_⟩
  have e : ∫⁻ n in T ⁻¹' s, bell c n = ∫⁻ n in s, bell c n := by
    rw [← m.setLIntegral_comp_preimage hs (bell_meas c)]
    refine lintegral_congr fun n => ?_
    unfold bell
    rw [T.norm_map]
  rw [Measure.map_apply m.measurable hs,gauss_eq,Measure.smul_apply,Measure.smul_apply,
    withDensity_apply _ (m.measurable hs),withDensity_apply _ hs,e]

theorem gauss_exp {c : ℝ} (hc : 0 < c) :
    ∫⁻ n, ENNReal.ofReal (Real.exp (c/2 * ‖n‖^2)) ∂gauss V c = ENNReal.ofReal (spread V) := by
  have m : Measurable fun n : V => ENNReal.ofReal (Real.exp (c/2 * ‖n‖^2)) := by fun_prop
  rw [gauss_eq,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (bell_meas c) m]
  have e : ∫⁻ n : V, (bell (V := V) c * fun n : V => ENNReal.ofReal (Real.exp (c/2 * ‖n‖^2))) n =
      ∫⁻ n : V, bell (c/2) n := by
    refine lintegral_congr fun n => ?_
    simp only [Pi.mul_apply,bell]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  have hc2 : 0 < c/2 := half_pos hc
  have p : 0 < (Real.pi/c)^(Module.finrank ℝ V / 2 : ℝ) := by positivity
  rw [e,bell_mass hc,bell_mass hc2,smul_eq_mul,← ENNReal.ofReal_inv_of_pos p,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr p.le)]
  congr 1
  have h : Real.pi/(c/2) = 2 * (Real.pi/c) := by ring
  rw [h,Real.mul_rpow (by norm_num) (by positivity),spread]
  field_simp

/-- **The moments of the Gaussian law.** -/
theorem gauss_small {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Small (gauss V c) (2*k) (fun n : V => n) (k * √(2 * spread V / c)) := by
  have := gauss_prob (V := V) hc
  have Q1 := spread_one V
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have me : AEStronglyMeasurable (fun n : V => Real.exp (c/2 * ‖n‖^2)) (gauss V c) :=
    (by fun_prop : Continuous fun n : V => Real.exp (c/2 * ‖n‖^2)).aestronglyMeasurable
  have l := gauss_exp (V := V) hc
  have ie : Integrable (fun n : V => Real.exp (c/2 * ‖n‖^2)) (gauss V c) :=
    (lintegral_ofReal_ne_top_iff_integrable me (Filter.Eventually.of_forall fun n =>
      (Real.exp_pos _).le)).mp (by rw [l]; exact ENNReal.ofReal_ne_top)
  have be : ∫ n, Real.exp (c/2 * ‖n‖^2) ∂gauss V c = spread V := by
    rw [← ofReal_integral_eq_lintegral_ofReal ie (Filter.Eventually.of_forall fun n =>
      (Real.exp_pos _).le)] at l
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun n => (Real.exp_pos _).le)
      (zero_le_one.trans Q1)).mp l
  let A : ℝ := (2/c)^k * k.factorial
  have A0 : 0 ≤ A := by positivity
  have pt (n : V) : ‖n‖^(2*k) ≤ A * Real.exp (c/2 * ‖n‖^2) := by
    have a := Real.pow_div_factorial_le_exp (x := c/2 * ‖n‖^2) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at a
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (2/c)^k by positivity)
    have e : (2/c)^k * (c/2 * ‖n‖^2)^k = ‖n‖^(2*k) := by
      rw [← mul_pow,pow_mul]
      congr 1
      field_simp
    rw [e] at b
    refine b.trans_eq ?_
    simp only [A]
    ring
  have i : Integrable (fun n : V => ‖n‖^(2*k)) (gauss V c) := by
    refine (ie.const_mul A).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pt n
  refine (Small.iff_integral (by omega)).mpr
    ⟨by positivity,continuous_id.aestronglyMeasurable,i,?_⟩
  calc ∫ n : V, ‖n‖^(2*k) ∂gauss V c
      ≤ ∫ n : V, A * Real.exp (c/2 * ‖n‖^2) ∂gauss V c := integral_mono i (ie.const_mul A) pt
    _ = (2/c)^k * k.factorial * spread V := by rw [integral_const_mul,be]
    _ ≤ (2/c)^k * k^(2*k) * spread V^k := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (le_self_pow₀ Q1 (by omega)) (by positivity) (by positivity)
        have a : (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
        exact a.trans (pow_le_pow_right₀ k1 (by omega))
    _ = _ := by
        have s : √(2 * spread V / c)^2 = 2 * spread V / c := Real.sq_sqrt (by positivity)
        rw [mul_pow,pow_mul (√_),s,div_pow,div_pow,mul_pow]
        ring

end

/-! ## Isometries of the matrices -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- Multiplication by a unitary matrix from the left. -/
def leftIso (u : Uni N) : Matrix N N ℂ ≃ₗᵢ[ℝ] Matrix N N ℂ where
  toFun A := (u : Matrix N N ℂ) * A
  invFun A := (u : Matrix N N ℂ)ᴴ * A
  map_add' A B := Matrix.mul_add _ _ _
  map_smul' c A := Matrix.mul_smul _ _ _
  left_inv A := by
    change (u : Matrix N N ℂ)ᴴ * ((u : Matrix N N ℂ) * A) = A
    rw [← Matrix.mul_assoc,star_mul_coe,Matrix.one_mul]
  right_inv A := by
    change (u : Matrix N N ℂ) * ((u : Matrix N N ℂ)ᴴ * A) = A
    rw [← Matrix.mul_assoc,coe_mul_star,Matrix.one_mul]
  norm_map' A := norm_uni_mul u A

/-- Conjugation with a unitary matrix. -/
def turnIso (u : Uni N) : Matrix N N ℂ ≃ₗᵢ[ℝ] Matrix N N ℂ where
  toFun A := (u : Matrix N N ℂ) * A * (u : Matrix N N ℂ)ᴴ
  invFun A := (u : Matrix N N ℂ)ᴴ * A * (u : Matrix N N ℂ)
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  left_inv A := by
    change (u : Matrix N N ℂ)ᴴ * ((u : Matrix N N ℂ) * A * (u : Matrix N N ℂ)ᴴ) * u = A
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ _ (u : Matrix N N ℂ),star_mul_coe,Matrix.mul_one,
      ← Matrix.mul_assoc,star_mul_coe,Matrix.one_mul]
  right_inv A := by
    change (u : Matrix N N ℂ) * ((u : Matrix N N ℂ)ᴴ * A * u) * (u : Matrix N N ℂ)ᴴ = A
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ _ (u : Matrix N N ℂ)ᴴ,coe_mul_star,Matrix.mul_one,
      ← Matrix.mul_assoc,coe_mul_star,Matrix.one_mul]
  norm_map' A := by
    change ‖(u : Matrix N N ℂ) * A * (u : Matrix N N ℂ)ᴴ‖ = ‖A‖
    rw [norm_mul_star,norm_uni_mul]

/-- The adjoint matrix. -/
def starIso : Matrix N N ℂ ≃ₗᵢ[ℝ] Matrix N N ℂ where
  toFun A := Aᴴ
  invFun A := Aᴴ
  map_add' A B := Matrix.conjTranspose_add _ _
  map_smul' c A := by
    rw [Matrix.conjTranspose_smul,star_trivial]
    rfl
  left_inv A := Matrix.conjTranspose_conjTranspose A
  right_inv A := Matrix.conjTranspose_conjTranspose A
  norm_map' A := Matrix.frobenius_norm_conjTranspose A

end

/-! ## The law of the unitary noise -/

section
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

theorem shift_meas (s : Matrix N N ℂ) :
    Measurable fun n : Matrix N N ℂ => near (s + (2:ℝ) • n) :=
  near_meas.comp (by fun_prop : Continuous fun n : Matrix N N ℂ => s + (2:ℝ) • n).measurable

variable (N) in
/-- The law of the nearest unitary matrix to 1 + ω, where ω = 2n and the density of n is
proportional to exp(-c‖n‖²). -/
def kick (c : ℝ) : Measure (Uni N) :=
  (gauss (Matrix N N ℂ) c).map fun n => near (1 + (2:ℝ) • n)

theorem kick_prob {c : ℝ} (hc : 0 < c) : IsProbabilityMeasure (kick N c) := by
  have := gauss_prob (V := Matrix N N ℂ) hc
  exact Measure.isProbabilityMeasure_map (shift_meas 1).aemeasurable

/-- An isometry T of the matrices which acts on the nearest unitary matrix as τ. -/
theorem kick_move (c : ℝ) (T : Matrix N N ℂ ≃ₗᵢ[ℝ] Matrix N N ℂ) {τ : Uni N → Uni N}
    (mτ : Measurable τ) (h : ∀ M w, Best M w → Best (T M) (τ w)) : MeasurePreserving τ (kick N c)
      ((gauss (Matrix N N ℂ) c).map fun n => near (T 1 + (2:ℝ) • n)) := by
  have g := gauss_isometry c T
  have a := (gauss_ac (V := Matrix N N ℂ) c).ae_le (near_best (1 : Matrix N N ℂ))
  have b := g.quasiMeasurePreserving.ae
    ((gauss_ac (V := Matrix N N ℂ) c).ae_le (near_best (T 1)))
  refine ⟨mτ,?_⟩
  rw [kick,Measure.map_map mτ (shift_meas 1)]
  conv_rhs => rw [← g.map_eq,Measure.map_map (shift_meas _) g.measurable]
  refine Measure.map_congr ?_
  filter_upwards [a,b] with n hn hn'
  have e : T (1 + (2:ℝ) • n) = T 1 + (2:ℝ) • T n := by rw [map_add,map_smul]
  have k := h _ _ hn
  rw [e] at k
  exact k.unique hn'

/-- The law is invariant under the inverse. -/
theorem kick_inv (c : ℝ) : MeasurePreserving (fun g => g⁻¹) (kick N c) (kick N c) := by
  have a := kick_move c starIso (τ := fun g : Uni N => g⁻¹) continuous_inv.measurable
    fun M w h => h.star
  have e : starIso (1 : Matrix N N ℂ) = 1 := Matrix.conjTranspose_one
  rwa [e] at a

/-- The law is invariant under conjugation. -/
theorem kick_turn (c : ℝ) (u : Uni N) :
    MeasurePreserving (fun g => u * g * u⁻¹) (kick N c) (kick N c) := by
  have a := kick_move c (turnIso u) (τ := fun g : Uni N => u * g * u⁻¹)
    (by fun_prop : Continuous fun g : Uni N => u * g * u⁻¹).measurable fun M w h => h.mul u u⁻¹
  have e : turnIso u (1 : Matrix N N ℂ) = 1 := by
    change (u : Matrix N N ℂ) * 1 * (u : Matrix N N ℂ)ᴴ = 1
    rw [Matrix.mul_one,coe_mul_star]
  rwa [e] at a

theorem kick_left (c : ℝ) (s : Uni N) : MeasurePreserving (fun g => s * g) (kick N c)
    ((gauss (Matrix N N ℂ) c).map fun n => near ((s : Matrix N N ℂ) + (2:ℝ) • n)) := by
  have a := kick_move c (leftIso s) (τ := fun g : Uni N => s * g)
    (by fun_prop : Continuous fun g : Uni N => s * g).measurable fun M w h => by
      have k := h.mul s 1
      rwa [Submonoid.coe_one,Matrix.mul_one,mul_one] at k
  have e : leftIso s (1 : Matrix N N ℂ) = s := Matrix.mul_one _
  rwa [e] at a

/-- **The size of the noise.** -/
theorem kick_small {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Small (kick N c) (2*k) (fun g => (g : Matrix N N ℂ) - 1)
      (4 * (k * √(2 * spread (Matrix N N ℂ) / c))) := by
  have a := (gauss_small (V := Matrix N N ℂ) hc hk).norm.const_mul (show (0:ℝ) ≤ 4 by norm_num)
  have mg : Continuous fun g : Uni N => (g : Matrix N N ℂ) - 1 :=
    continuous_subtype_val.sub continuous_const
  have := kick_prob (N := N) hc
  have m := (WilsonField.cont_int (kick N c) mg).aestronglyMeasurable
  have b : Small (gauss (Matrix N N ℂ) c) (2*k)
      (fun n => (near (1 + (2:ℝ) • n) : Matrix N N ℂ) - 1)
      (4 * (k * √(2 * spread (Matrix N N ℂ) / c))) :=
    a.of_le (m.comp_measurable (shift_meas 1)) fun n => by
      refine (near_dist _).trans_eq ?_
      rw [add_sub_cancel_left,norm_smul,Real.norm_two]
      ring
  refine ⟨b.nonneg,m,?_⟩
  rw [kick,eLpNorm_map_measure m (shift_meas 1).aemeasurable]
  exact b.le

variable {ι : Type} [Fintype ι]

/-- **The nearest unitary matrices to s + ω are s times independent unitary noise.** -/
theorem kick_shift {c : ℝ} (hc : 0 < c) (s : ι → Uni N) {h : (ι → Uni N) → ℝ≥0∞}
    (mh : Measurable h) : ∫⁻ n, h (fun i => near ((s i : Matrix N N ℂ) + (2:ℝ) • n i))
      ∂Measure.pi (fun _ => gauss (Matrix N N ℂ) c) =
        ∫⁻ g, h (s * g) ∂Measure.pi (fun _ => kick N c) := by
  have := gauss_prob (V := Matrix N N ℂ) hc
  have (i : ι) : IsProbabilityMeasure
      ((gauss (Matrix N N ℂ) c).map fun n => near ((s i : Matrix N N ℂ) + (2:ℝ) • n)) :=
    Measure.isProbabilityMeasure_map (shift_meas _).aemeasurable
  have a := measurePreserving_pi (fun _ : ι => gauss (Matrix N N ℂ) c)
    (fun i => (gauss (Matrix N N ℂ) c).map fun n => near ((s i : Matrix N N ℂ) + (2:ℝ) • n))
    (f := fun i n => near ((s i : Matrix N N ℂ) + (2:ℝ) • n)) fun i => ⟨shift_meas _,rfl⟩
  have b := measurePreserving_pi (fun _ : ι => kick N c)
    (fun i => (gauss (Matrix N N ℂ) c).map fun n => near ((s i : Matrix N N ℂ) + (2:ℝ) • n))
    (f := fun i g => s i * g) fun i => kick_left c (s i)
  exact (a.lintegral_comp mh).trans (b.lintegral_comp mh).symm

end

end
end Theory.WilsonGaussLaw
